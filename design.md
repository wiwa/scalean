# How scalean checks an export

`Env.add` checks a stream of declarations and returns an extended environment or the first error in input order.
A verdict on a file also depends on the reader decoding the declarations faithfully and the CLI reporting the result correctly.
The [repository guide](GUIDE.md) traces one theorem through all three modules.

## Trust assumptions

An axiom introduces a constant with a type and no proof.
The kernel checks that the type is well formed.
It imposes no restriction on which axioms an export can declare.
For instance, an export can declare `sorryAx` and use it to prove a theorem.

Arithmetic introduces a separate assumption.
For operations such as `Nat.add`, [Literals](kernel/src/scalean/kernel/Literals.scala) checks the signature and computes on literals using Scala's `BigInt`.
The kernel assumes the operation's body agrees with this computation.

Consider an export that defines `Nat.add : Nat → Nat → Nat` to return zero.
Unfolding the definition justifies `addIsZero (x y : Nat) : Nat.add x y = 0` by reflexivity.
At `addIsZero 2 3`, literal evaluation gives `Nat.add 2 3 ≡ 5`.
The checker therefore accepts `addIsZero 2 3` as an argument to a theorem of type `5 = 0 → False`.
The file proves `False` without declaring an axiom.

[Lean 4.36](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp) also recognises these operations by name.
Both checkers accepted this example and rejected it with the same function named `Nat.testAdd`.
Checking the exact bodies across releases would require tracking changes to the prelude definitions.
For example, [con-leche](https://github.com/leanprover/con-leche/blob/ac26ce1b1888592fb5677145bd033836deb19835/README.md) embeds definitions from several Lean releases for this comparison.

The `kernel` module depends only on the Scala and Java standard libraries.
Its public API exposes the data types, `KernelError`, and the operations on `Env`.
Only `Env.empty` and `Env.add` construct environments.
The implementation relies on Scala visibility to limit accidental misuse.
Any Scala source can declare `package scalean.kernel` and access definitions marked `private[kernel]`.

## Reading an export

The reader parses each nonblank line as a separate JSON record.
A record can refer to names (`Name`), universe levels (`Level`) and terms (`Expr`) by indices defined earlier in the file.
In the CLI, two threads parse lines ahead of the thread that resolves indices and emits declarations.
The reader puts a malformed or unsupported line into the stream as an error at that position.
This lets the kernel report an earlier invalid declaration even if the reader discovers the bad line first.

The reader keeps binder names for diagnostics and discards binder annotations such as implicitness.
The kernel compares terms up to binder names.
It also ignores the `nondep` hint on `let` expressions.
Expression metadata (`mdata`) is harder to discard.
Lean looks through it when inferring a type, yet a constructor whose result type is wrapped in metadata can fail an inductive check.
scalean declines files containing `mdata` records.
[Lean's exporter](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Basic.lean) strips metadata and clears `nondep` by default.
With `--export-mdata`, both can affect [structural comparison](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/expr_eq_fn.cpp).

Following [Lean's replay procedure](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean),
[ExportReader.isUnsafe](reader/src/scalean/reader/ExportReader.scala) skips unsafe and partial definitions, unsafe axioms and unsafe opaque constants.
Theorems and quotient records have no safety flag.
In an inductive block, a single safe type triggers checking of the whole block.
If all types are unsafe, the reader skips the block only if all its constructors and recursors are unsafe too.
Otherwise it reports a malformed record.
A skipped constant is unavailable to subsequent checks.

## Parallel checking

Suppose the file declares `P : Prop` and then `h : P`.
A worker can check `h` while another is still checking `P`.
The worker checking `h` sees `P` exactly as the file declares it.
The worker checking `P` sees neither declaration.

[Stated](kernel/src/scalean/kernel/Stated.scala) holds these immutable snapshots.
`Stated.declare` rejects duplicate names.
[Env.add](kernel/src/scalean/kernel/Env.scala) checks each declaration against the snapshot **before** it was added.
A definition therefore cannot assume itself.
The kernel owns the worker queue because deciding when to return an `Env` is part of checking.

For a successful run, the justification is by induction on the file order.
The first declaration passed in the starting environment.
Suppose the first *n* declarations form a valid extension.
The next check used exactly that extension, so its success justifies adding one more declaration.
This argument requires every constant in a worker's snapshot to match the constant that the earlier check justifies.

The caller examines results in input order.
If a declaration fails, work already running on later declarations may have used invalid assumptions.
Those results are discarded.
After the last declaration, `Env.add` waits for all outstanding checks and calls `Stated.complete` before it can return an environment.

### Forward references

When a worker reports a missing constant, `Env.add` looks for a later declaration that supplies it.
Finding one changes a rejection into a decline.
For example, a later `Quot` supplies `Quot.lift` even if the file has no separate `Quot.lift` record.

The caller may already have added that declaration to its snapshot.
If the name is missing there, the caller uses [Decl.supplies](kernel/src/scalean/kernel/Decl.scala) to search the remaining declarations up to the first input error.
The search includes a block that failed to enter the snapshot, for example one that supplies the missing `x` but repeats another name.
Otherwise the verdict could depend on how far the caller had read when the worker finished.

### Generated constants

An inductive record includes types, constructors, recursors, counts and flags.
[Inductive.constants](kernel/src/scalean/kernel/Inductive.scala) checks the type and constructor signatures and generates the recursors and derived fields.
[Decls.generatedAsStated](kernel/src/scalean/kernel/Decls.scala) compares the two sets of constants by name.
A missing, extra or different constant fails the check.
The comparison is structural, so the generated terms must even simplify universe expressions the way Lean does.

For a nested occurrence such as a field `List Tree` in `Tree`, [Nested](kernel/src/scalean/kernel/Nested.scala) makes an auxiliary copy of `List` specialised to `Tree`.
The two types can then be checked as a mutual inductive declaration.
To prevent accidental references to temporary constants, the kernel rejects references under `_nested` in type and constructor signatures.
It skips existing type names when choosing an auxiliary name such as `_nested.List_1`.
An existing constructor or recursor name can still cause a collision.
The translation back removes the auxiliary types and constructors, and expresses the auxiliary recursors in terms of the original types.

A second check guards against mistakes in generation.
With the whole block in scope, `Inductive.requireSound` type-checks each generated constructor and recursor signature.
For each computation rule it checks a recursor application to the corresponding constructor, reduces the application, and checks that the result has the same type.

Quotients have a different input format.
The first quotient record triggers [Quot.declare](kernel/src/scalean/kernel/Quot.scala) on the calling thread.
It checks the shape of `Eq`, generates `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, and checks their types.
Each supplied record must match its generated constant.
`Stated` keeps a separate set of names seen in quotient records so it can [reject duplicates](tests/bad/quot-duplicate.ndjson).
The [first quotient record can be `Quot.mk`](tests/good/quot-mk-first.ndjson).
By the end of the file, [`Quot` itself must have appeared](tests/bad/quot-without-quot.ndjson).
Only constants with the corresponding `QuotKind` have quotient reduction rules.

## Terms and universes

Lean terms share subterms. If each node of a chain uses its child twice, printing the entire tree doubles the output at every step.
[Expr](kernel/src/scalean/kernel/Expr.scala) uses object identity to recognise repeated subterms during traversal.
Substitution also accounts for binder depth, since the same de Bruijn index can refer to different binders at different depths.
Structural comparison remembers pairs of nodes so that even two independently built copies of a shared graph can be compared efficiently.
For small terms, substitution and comparison can finish before allocating a table.

Each `Expr` packs a hash, a binder count and two flags into one `Long`.
The count is the number of enclosing binders needed to bind all loose variables.
The flags indicate free variables and universe parameters.
These summaries let substitution skip entire subterms.
A matching summary is only a reason to compare the terms structurally.

To check `fun x : A => b`, the kernel opens the body by replacing the bound variable with a fresh `FVar`.
The variable stores its own type `A` and an identifier unique within the check.
Substituting terms with no loose bound variables avoids shifting indices inside them.
A `let` substitutes its value immediately.
Multiple uses share the same term, though the checker can visit that value more than once.

A universe level denotes a function from assignments of its parameters to natural numbers.
[Level](kernel/src/scalean/kernel/Level.scala) decides `a ≤ b` for all assignments.
The expression `imax u v` is zero if `v = 0`, and `max u v` otherwise.
When a parameter prevents that decision, the algorithm splits into the cases where it is zero and where it is positive.
Each branch eventually compares maxima of constants and terms of the form `parameter + offset`.
The worst case is exponential in the number of parameters that require a split.

## Type checking and reduction

[Infer](kernel/src/scalean/kernel/Infer.scala), [Reduce](kernel/src/scalean/kernel/Reduce.scala) and [DefEq](kernel/src/scalean/kernel/DefEq.scala) are mutually recursive.
For example, checking an application may require reducing the function's type to expose a binder.
The checker then compares the argument's type with the binder's domain by definitional equality.
That comparison may itself require type inference to recognise proofs.

`Reduce.whnf` reduces a term to weak head normal form.
For example, it stops at a lambda without reducing the body.
During equality checking, `DefEq` can leave a definition folded to compare applications of the same function.
If `a` and `b` are equal, then `f a` and `f b` are equal.
If the arguments differ, unfolding `f` may still settle the comparison.
For `f := fun _ : Nat => 0`, both applications reduce to zero.

### `Check` and `Checked`

`Check[A]` is an alias for `Either[KernelError, A]`.
A `Left` stops the check.
In a `Check[Option[A]]`, `Right(None)` lets the caller try another rule.
For example, a recursor may have too few arguments to reduce.

`Checked` is an opaque subtype of `Expr`.
It represents a term that is well typed in the current environment under its free-variable hypotheses and has no loose bound variables.
`whnf`, `isDefEq` and `typeOf` require this guarantee.
[Checked.scala](kernel/src/scalean/kernel/Checked.scala) lists the ways a term can acquire it.
For example, Scala checks that each argument passed to `Checked.applied` is a `Checked` term.
The caller still has to establish that each argument fits the corresponding domain of the function.

Here “well typed” refers to Lean's type theory.
Subject reduction gives a reduct the type of the original term.
A particular checking algorithm can nevertheless fail to check the reduct afresh because its equality test is incomplete.
In [The Type Theory of Lean](https://github.com/digama0/lean-type-theory/blob/v1.0/typesys.tex),
Carneiro discusses non-transitivity of algorithmic equality in §3.1.1 and relates reduction, algorithmic equality and typed equality in Lemma 3.4.

### Proof arguments

Consider `dep : (p : Prop) → p → A`.
To establish `dep P h₁ ≡ dep Q h₂` by congruence, the checker must compare `P` with `Q`.
If they are equal, both proofs establish the same proposition because both applications are well typed.
Proof irrelevance then gives `h₁ ≡ h₂` without inspecting either proof.

`Infer.proofPlaces` identifies binders whose domain is a proposition for every assignment of the universe parameters.
`DefEq.sameArgsOf` skips those positions when the heads agree.
The justification proceeds in binder order.
If all the other comparisons succeed, equality of the preceding arguments makes the two domains at each skipped position equal.
This reasoning also covers the shortcut that compares the remaining arguments in reverse order.

The typing precondition matters even for terms built inside the kernel.
One [literal test](kernel/test/src/scalean/kernel/LiteralsSuite.scala) compares `"a"` with `String.ofList [Char.ofNat h]`.
In this test `h : P` proves a proposition and `Char.ofNat` has type `P → Char`.
Expanding the literal would introduce the ill-typed term `Char.ofNat 97`.
The [proof argument shortcut](kernel/test/src/scalean/kernel/ProofArgsSuite.scala) could then skip the comparison of `97` with `h`.
The kernel checks the signature of `Char.ofNat` before expansion and declines in this case.

### Names with special rules

[Literals.asks](kernel/src/scalean/kernel/Literals.scala) specifies the declarations required for each literal rule.

- `Nat` must be an inductive type in `Type` with constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat`.
  Without this check, a function named `Nat.succ` that always returns zero would make `Nat.succ 4` reduce to both `5` and `0`.
- An arithmetic operation must have the expected type.
  Comparisons also require `Bool` with constructors `Bool.false` and `Bool.true`.
  The operations' bodies are [trusted](#trust-assumptions).
- A string literal expands to `String.ofList` applied to a list of characters.
  The kernel checks the declarations for numbers and the signatures of `String`, `Char`, `Char.ofNat`, `List`, `List.nil`, `List.cons` and `String.ofList`.
  Checking only `String : Type` would allow a literal to inhabit a type declared with no constructors.

When an argument has the form `eagerReduce _ _`, `Infer` enables arithmetic on terms with free variables during the type comparison.
When generating recursors, `Inductive.local` removes wrappers such as `optParam`, `autoParam`, `outParam` and `semiOutParam`
only if the wrapped type is definitionally equal to its contents.
A [regression file](tests/bad/recursor-through-optparam.ndjson) gives `optParam` a different meaning.

### Caches

Each call to [Checker.run](kernel/src/scalean/kernel/Checker.scala) allocates a `Memo` for one declaration or one generated constant.
It holds the free-variable counter and the caches for the judgements.
The workers share immutable terms, constants and snapshots.
A temporary extension shares its memo with the original environment.
After leaving the extension, callers must avoid checking terms that mention its extra constants.
Otherwise a cached result could make an out-of-scope constant appear valid.

`Infer` has separate caches for checking a term and inferring the type of a term already known to be well typed.
Reusing the latter result during checking could bypass validation.
`DefEq` records successful comparisons as pairs.
Inferring `a ≡ c` from cached pairs `a ≡ b` and `b ≡ c` would assume transitivity of the algorithm.
`Reduce.whnfCore` leaves individual recursor and quotient steps out of its cache.
Keeping an entry for every constructor encountered during evaluation costs too much memory.

## Differences from Lean

The reference for export checking is `leanchecker --from-export` from Lean 4.36.0.
The table summarises source inspection and tests on small exports, with [con-leche at `ac26ce1`](https://github.com/leanprover/con-leche/tree/ac26ce1b1888592fb5677145bd033836deb19835) as a second reference.
Each row isolates one rule.
Other checks can decide a file first.
For instance, con-leche normally ignores the declaration of `sorryAx` but rejects proofs that use it.

| Input | Lean 4.36 | con-leche | scalean |
|---|---|---|---|
| Version outside `3.1.x` | Skips the header | Skips the version | Declines |
| Unknown declaration tag | Rejects | Stops with an error | Declines |
| JSON integer outside the signed 64-bit range | Reads it | Reads it | Declines |
| Expression metadata | Can affect the verdict | Stops with an error | Declines |
| [Different `nondep` flags in a recursor and constructor](tests/good/let-marks-differ.ndjson) | Rejects | Accepts | Accepts |
| Reference to a valid later declaration | Checks dependencies first | Rejects | Declines |
| Earlier axiom named `_nested.List_1.cons` or `_nested.List_1.rec` in the two `Tree` tests | Accepts both | Declines at the axiom | Rejects both |
| `Sort (max u (imax u v))` checked against `Type (max u v)` | Rejects | Accepts | Accepts |
| A literal lacks a required declaration | Assigns the literal its type | Supplies `Nat` and declines strings with missing constants | Rejects |
| A literal rule encounters an unexpected prelude signature | Reduces by name | Rejects a redefined `Nat` and declines unfamiliar string signatures | Declines |
| An arithmetic operation has the right signature and a different body | Trusts the operation | Checks the body and may decline | Trusts the operation |
| Evaluating `Nat.pow 1 4294967296` | Rejects | Rejects | Rejects |
| `Nat.pow 2 16777217 = Nat.shiftLeft 1 16777217` by reflexivity at default limits | Rejects on 64-bit systems | Rejects | Accepts |

The integer limit applies to JSON numbers such as table indices.
Lean exports a natural number literal as a decimal string in `natVal`, which the reader converts to `BigInt`.

The two `Tree` tests declare an axiom with the name of a temporary
[constructor](tests/bad/nested-aux-ctor-name-taken.ndjson) or [recursor](tests/bad/nested-aux-rec-name-taken.ndjson).
scalean sees the axiom first and rejects the duplicate name while checking `Tree`.
[Lean's replay](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean#L176-L189) visits `Tree.node` first in both files, so it checks the dependency `Tree` before the axiom.
The temporary names are gone by the time Lean adds the axiom.
Replaying the axiom first makes Lean reject both files.
Moving it to the end of the file makes scalean accept both.

The universe example follows from `max u (imax u v) = max u v`.
For `v = 0` both sides equal `u`.
For positive `v`, the inner `imax` is already `max u v`.
[Lean compares normal forms](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/level.cpp), which can miss this equality.

### How to classify a new case

Follow Lean when the two references disagree, subject to the exceptions below.
Treat an unexplained difference as a bug.

Reject an invalid declaration or malformed input.
A missing constant used by a term counts as an error, including a constant needed to expand a literal.
If a later declaration supplies the name, scalean [declines the forward reference](#forward-references).

Decline an unsupported format or construct, an unmet prelude requirement for a shortcut, or a check that exhausts the stack.
For exports made with the default settings and Lean's standard prelude in a supported version, only resource exhaustion should prevent a verdict.
An internal checker failure has its own exit code.

A different acceptance or rejection needs a justification in the type theory, as in the universe example.
Three cases need further work.
Trusting arithmetic bodies can admit a false proof.
Temporary name collisions and arithmetic size limits can cause a rejection even when the declaration is valid.

Record each difference here and mark the decision in the source with `TODO(disagreement)`.
Give the reason for the difference and say what would prompt another look.
Link to this section for the reference results.
Flag potential upstream bugs with a reproducing example when possible.

## Resource limits

The kernel rejects number literals larger than 128 MiB in binary and checks arithmetic results against the same limit.
[Literals](kernel/src/scalean/kernel/Literals.scala) also bounds exponents and left shifts of nonzero numbers by `2³² − 1`.
Exceeding a bound gives `KernelError.TooLarge`.

Before computing `2^n`, all three checkers estimate the space needed by multiplying the size of the base by `n`.
On a 64-bit machine, [Lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/object.cpp#L1671-L1675)
and [con-leche](https://github.com/leanprover/con-leche/blob/ac26ce1b1888592fb5677145bd033836deb19835/ConLeche/Cached/StateC.lean#L145-L155) count eight bytes for `2`.
scalean counts one byte.
At `n = 16,777,217`, the eight-byte estimate exceeds 128 MiB, although the result takes just over 2 MiB.
This accounts for the last row of the table.

The reader retains indexed terms for the duration of the file.
Peak memory also depends on the largest proofs under active checking and their caches.
The CLI requests a 1 GiB stack for each parser, each checking worker and the thread that calls `Env.add`.
The caller may need it for quotient checks.

Stack exhaustion during recursive checking or parsing produces a decline.
The depth at which that happens varies as the JVM compiles methods.
Input order fixes which failure takes precedence, but a term near the stack limit can finish on one run and exceed the limit on another.
In a test with a term nested a million levels deep, scalean accepted, con-leche stopped with an internal error, and Lean was still running after 120 seconds.
That experiment established no exact depth limit.

### Measurements behind the design

These measurements compare individual changes to the original implementation.
They come from separate experiments.

- On `navier-stokes-euler`, substitution accounted for about 40% of checking thread time.
  Beta reduction accounted for 10% of the total, instantiating constants at universe levels for 12%, and computing application types for 8%.
  Delaying substitution during beta reduction would address only the first of those costs.
- Comparing proof arguments accounted for about 44 of 115 seconds of checking time on that export.
  With four threads, skipping proof positions reduced elapsed time from 32 to 22 seconds on `navier-stokes-euler` and from 156 to 97 seconds on Mathlib.
  The change had little effect on `init` or `std`.
- Sharing closed-term equalities between declarations allowed a worker to avoid deep recursion only if another worker had already cached the answer.
  Removing that cache increased the four-thread time on `navier-stokes-euler` from 22.2 to 25.7 seconds, with similar relative costs on `init` and `std`.
  Removing a second shared cache for universe instantiations brought the time to 28.7 seconds.
  Timings on Mathlib and `reachability` stayed within 2%.
- Introducing the opaque `Checked` type changed timings by less than the observed 3% run-to-run variation on those five exports.
- With roughly eight or more checking threads, resolving records in order limited throughput on `init` and `std`.
  Those checks took 3.4 and 4.8 seconds respectively.
