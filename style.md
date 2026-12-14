# Scala style

A reviewer should be able to open a kernel rule, identify its assumptions and compare it with the corresponding rule in Lean.
For example, the equation beside [Reduce.reduceRecursor](kernel/src/scalean/kernel/Reduce.scala) shows which arguments survive reduction.
Compare it with the rules that [Inductive](kernel/src/scalean/kernel/Inductive.scala) generates.

When guidelines conflict, preserve the conditions for accepting a declaration first.
Of the implementations that meet those conditions, prefer the one that is easiest to audit and change.
Justify extra complexity for speed with a measurement on a representative export.
The [build](#what-the-build-enforces) checks the mechanical conventions.

## Data and invariants

Represent immutable kernel data with `enum` or `final case class`.
Workers share terms, constants and environments, and many of these values are cache keys.

Give a property its own type when confusing two values would silently bypass a check.
For example, `Env` and `Stated` both support constant lookup.
Only `Env` certifies that the checks have finished successfully.
Restrict construction to the sites that establish the property.
Private constructors and opaque types usually suffice.

An opaque `Long` keeps callers from treating the hash, binder count and flags in `Info` as a single number.
An ordinary count can stay an `Int`.
Name adjacent arguments such as `numParams` and `numFields` at the call site.
For a flag, write `whnfCore(e, cheapProj = true)`.
Use an enum when the alternatives have distinct meanings that callers need to see.

Derive `CanEqual` for data that supports equality.
With strict equality enabled, an accidental comparison such as `name == term` fails to compile.
For a small local result, give the tuple fields names, as in `(fvars: Vector[FVar], rest: Checked)`.
Use a case class if the same grouping has a meaning across several functions.
When only one shape is valid, store its components directly so callers can use them without a partial match.

## Rules and visibility

Keep each judgement in an object in its own file, such as `Infer`, `Reduce` or `DefEq`.
Import the operations a rule uses by name.
Put helpers and caches inside the object that owns them.
In Scala 3 a top-level `private` definition is visible throughout its package.
Use the top level for shared vocabulary such as `Check`, `fresh` and `constant`.

Expose the kernel's data types, `Env` and `KernelError` to callers.
Write explicit result types on public methods.
Keep the judgements and their intermediate state inside `scalean.kernel`.
When a file grows to several hundred lines, look for a second subject that deserves its own file.
Within a function, a comment marking a new phase often suggests a helper with a meaningful name.

Let the code follow the rule, including the order of its premises.
In definitional equality, a failed shortcut may leave another rule to try.
An unequal pair of sorts settles the comparison.
Make the difference visible in the result type and in the caller's branches.

A single `map` or `getOrElse` often reads well.
When a chain of combinators makes the reader reconstruct intermediate values, name the steps in a `for` or use a `match`.
Prefer a match to `Option.fold` when the empty and nonempty cases need separate explanations.

## Context and failure

Rules that use the environment, universe parameters or caches take `using Checker`.
A context function is useful when the caller installs a checker, as in `Checker.run` or `extending`.
A fallible rule returns `Check[A]`, an alias for `Either[KernelError, A]`.

Use `for` or `flatMap` to sequence dependent checks.
Match the result when the cases need different handling.
For a reduction rule with result `Check[Option[Checked]]`, the caller can distinguish three outcomes.

| Result | Meaning |
|---|---|
| `Right(Some(term))` | The rule produced a reduct. |
| `Right(None)` | The rule did not apply. The caller can try another. |
| `Left(error)` | Checking stops with this error. |

Translate expected JVM failures where their meaning is known.
The JSON parser can distinguish integer overflow from a missing digit.
The reader can attach a line number to a UTF-8 error.
`Checker.run` translates stack exhaustion into `KernelError.TooDeep`.
Let unexpected failures surface as internal errors.

Avoid `null` and casts.
For Java APIs with nullable results, handle the nullable type explicitly.
Use a pattern match to narrow a type, as `Infer.inferSort` does with `case Sort(level)`.

## State and performance

Keep mutable state local to a function or private to its owner.
For a cache, specify its lifetime, who may write it and why reusing an entry is sound.
For example, each `Checker.run` has a fresh `Memo`.
Only `DefEq` can record equalities, and only `Infer` can record inferred types.
A cache shared across workers could make the depth of recursion depend on scheduling.
See the [measurements behind the design](design.md#measurements-behind-the-design).

Keep side effects out of conditions unless the effect itself decides the branch.
In `Expr.exists` and `Inductive.requireUniformOccurrences`, the guard `!seen.add(...)` detects an earlier visit to a node.
Use a `while` loop for a cursor such as the position in a JSON line.
For term structure, prefer recursion or a collection operation.
Add `@tailrec` where the compiler can verify tail recursion.

Use `inline` on a measured hot path and explain the cost it avoids.
For example, substitution visits enough nodes for the per-node call in `Expr.mapChildren` to matter.
Use extension methods and opaque types when they simplify the calls.
Keep ownership visible in access paths such as `memo.equalities`.
Introduce a type class when there are several implementations or a language feature needs one, as with `CanEqual` and `TypeTest`.

## Names and comments

Use Lean's vocabulary, including `whnf`, `isDefEq`, `motive` and `major`.
Familiar abbreviations such as `Env`, `Decl` and `Expr` work when the context makes their meaning clear.

When editing a comment, ask what the reader would lose if it disappeared.

- State preconditions, invariants and trust assumptions the signature leaves implicit.
  The comment on `Checked.reducesTo` tells callers which fact they must justify.
- Give the reader a rule to check the implementation against.
  A recursor equation in Lean's notation is useful beside the Scala that constructs the same term.
- Explain why a comparison runs first or why a shortcut is sound.
  Keep the local obligation at the call site and link to [design.md](design.md) for shared arguments, tradeoffs and measurements.
- A sentence can orient the reader in a long rule.
  Cut walkthroughs that recite branches, assignments or calls in source order.
- Name or explain numeric constants beyond 0 and 1 so a reviewer can distinguish a tuned threshold from a limit in the theory or file format.

## Tests and review

Name a test for the behaviour it checks.
Show the input term and the expected result.
Exercise the same entry point as the checker when possible.
For a bug fix, include a regression that fails without the fix.
Use an export under [tests/](tests/) when a file can reproduce the bug.

- Which assumptions does the compiler enforce? Can the remaining obligations be checked at their point of use?
- Who can see any new state or call a newly exposed operation? Could worker timing affect the result?
- Does the change alter a verdict, including a decline? Follow the [comparison policy](design.md#how-to-classify-a-new-case) for differences from Lean or con-leche.
- Do the tests exercise the changed rule? Do the comments and documentation still describe it accurately?

## What the build enforces

[build.mill](build.mill) applies the compiler settings to all modules and tests.
`./mill __.lint` runs Scalafix and then Scalafmt.
`./mill __.lintCheck` fails if either would change the sources.

| Compiler option | Effect |
|---|---|
| `-Wall`, `-Werror` | Enable warnings including unused code, discarded values and shadowing. Treat warnings as errors. |
| `-deprecation`, `-feature` | Identify deprecated APIs and language features that require explicit opt-in. |
| `-Yexplicit-nulls` | Track nullable reference types. |
| `-language:strictEquality` | Require `CanEqual` evidence for the operand types of `==` and `!=`. |
| `-java-output-version 21` | Target JDK 21 bytecode and APIs. |

The build suppresses the warning about interpolation calling `toString`.
Names, levels and terms define `toString` for use in diagnostics.

[Scalafix](.scalafix.conf) disallows `null`, `return`, `throw`, `asInstanceOf`, XML literals and `finalize`.
A local exception needs `// scalafix:ok` and a reason.
For example, a test iterator can throw to simulate an I/O failure.
Scalafix groups Java, Scala, other and scalean imports in that order and removes redundant syntax.
Unused imports already fail compilation.

[Scalafmt](.scalafmt.conf) uses Scala 3 indentation syntax, a 100-column limit and `end` markers for definitions of at least 15 lines.

## Scala examples

The package boundaries and contextual parameters in [tasty-query](https://github.com/scalacenter/tasty-query) informed the organisation of the judgements.
[ox](https://github.com/softwaremill/ox) has examples of small files and comments that specify failure behaviour.
[LISA](https://github.com/epfl-lara/lisa) is another Scala proof checker whose kernel returns a judgement as a value.
