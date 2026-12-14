# Reading scalean

The [README example](README.md#check-a-lean-theorem) exports the theorem
`scaleanExample (p : Prop) : p → p := fun hp => hp`.
The last line of `ScaleanExample.ndjson` refers to earlier terms by index.

```json
{"thm":{"all":[1],"levelParams":[],"name":1,"type":4,"value":6}}
```

Look for the record with `"ie":4` to find the declared type `∀ p : Prop, p → p`.
The record with `"ie":6` gives the proof `fun p hp => hp`.

## Follow the proof

1. In the CLI, [Main.check](cli/src/scalean/cli/Main.scala) passes an iterator of declarations to the kernel.
   [ExportReader.read](reader/src/scalean/reader/ExportReader.scala) parses nonblank lines with [Json.parse](reader/src/scalean/reader/Json.scala).
   In `ExportReader.declaration`, the `"thm"` case looks up terms 4 and 6 and builds a `Constant.Theorem` inside a `Decl.Plain`.
2. [Env.add](kernel/src/scalean/kernel/Env.scala) gives the worker the constants available *before* this theorem.
   [Decls.requirePlain](kernel/src/scalean/kernel/Decls.scala) checks that the declared type is a proposition and calls `requireValue` on the proof.
3. [Infer.requireType](kernel/src/scalean/kernel/Infer.scala) checks the proof and compares its inferred type with the declared type.
   In this example the two types differ only in binder names, which [Expr.equals](kernel/src/scalean/kernel/Expr.scala) ignores.
   For harder comparisons, [DefEq.isDefEq](kernel/src/scalean/kernel/DefEq.scala) can reduce terms with [Reduce.whnf](kernel/src/scalean/kernel/Reduce.scala).
4. Once `Env.add` has the result for the whole file, [Verdict.of](cli/src/scalean/cli/Verdict.scala) chooses the exit code.
   To trace a failure, start with the corresponding `KernelError` or `ExportError` case and find where it is returned.

## Where to start an audit

- Can a later declaration rely on an unchecked constant?
  Compare [Stated](kernel/src/scalean/kernel/Stated.scala) with `Env` and follow the [argument for parallel checking](design.md#parallel-checking).
- Can an ill-typed term reach reduction?
  Read the preconditions in [Checked](kernel/src/scalean/kernel/Checked.scala) and check the callers.
  [Checker](kernel/src/scalean/kernel/Checker.scala) defines the separate result type `Check[A]`.
- Which facts does the kernel derive from an inductive declaration?
  Follow [Inductive.constants](kernel/src/scalean/kernel/Inductive.scala) through [Nested.flatten](kernel/src/scalean/kernel/Nested.scala)
  and back to `Decls.generatedAsStated`.
  [Quot.declare](kernel/src/scalean/kernel/Quot.scala) generates all four quotient constants on the first record.
- Which prelude definitions does the checker trust?
  Compare the signatures in [Literals.asks](kernel/src/scalean/kernel/Literals.scala) with the [arithmetic assumption](design.md#trust-assumptions).

The [build](build.mill) keeps the kernel independent of the reader and CLI.
The [conformance runner](conformance/src/scalean/conformance/Main.scala) exercises the CLI in separate processes on [export files](tests/).
Each module has Scala tests under `test/src`.
See the [test commands](README.md#build-and-test) and [Scala conventions](style.md).
