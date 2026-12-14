# scalean

scalean is an experimental Lean 4 kernel written in Scala 3.
It checks declarations in the newline-delimited JSON files that Lean 4.36 exports (format 3.1).

AI Usage: currently 99% AI-generated.
Claude contributed to the original implementation and Codex to revisions of the Scala code and documentation.

## What acceptance means

scalean checks proofs against the axioms in the export.
It checks the type of each axiom and takes the axiom itself on trust.
If the export declares `sorryAx`, a proof containing `sorry` can pass.

The kernel also assumes Lean's standard definitions of arithmetic on `Nat`.
For example, it can compute `Nat.add 2 3` as `5` after checking the type of `Nat.add`.
If the export defines addition differently, scalean can accept a proof of `False` even without axioms.

The reader skips unsafe and partial declarations.
A checked declaration that depends on a skipped constant will fail because the constant is missing.
See the [trust assumptions](design.md#trust-assumptions) and [differences from Lean](design.md#differences-from-lean).

## Check a Lean theorem

Start in the repository root with JDK 21 or later and Elan installed.
Mill downloads the build dependencies.
Lean 4.36.0 includes `leanexport`.

```sh
./mill cli.assembly
elan toolchain install leanprover/lean4:v4.36.0

cat > ScaleanExample.lean <<'EOF'
theorem scaleanExample (p : Prop) : p → p := fun hp => hp
EOF

elan run leanprover/lean4:v4.36.0 lean -o ScaleanExample.olean ScaleanExample.lean
LEAN_PATH="$PWD" elan run leanprover/lean4:v4.36.0 leanexport \
  ScaleanExample -- scaleanExample > ScaleanExample.ndjson
out/cli/assembly.dest/out.jar ScaleanExample.ndjson
```

The last command exits with status 0 and prints nothing.
The [repository guide](GUIDE.md) follows this theorem from its JSON record to the kernel's type check.

## Command line

Run the assembled jar from a Unix shell with JDK 21 or later.

```text
out/cli/assembly.dest/out.jar [-j <threads>] <export-file>
```

| Exit code | Meaning |
|---|---|
| 0 | Accept. All declarations submitted to the kernel passed. |
| 1 | Reject. The reader found malformed input or the kernel found an invalid declaration. |
| 2 | Decline. The checker could not decide, for example because it encountered an unsupported record or ran out of stack. |
| 64 | Invalid command line. |
| 66 | The input file is missing, unreadable or a directory. |
| 70 | Internal checker error. |

For a rejection or decline, scalean prints the reason to standard error.
Only codes 0, 1 and 2 from scalean carry a verdict.
The JVM can also exit with code 1 before scalean starts, for example if it cannot parse `JAVA_OPTS`.
In that case it prints a startup error without the `scalean: reject:` prefix.

`-j` sets the number of workers checking declarations and must be positive.
It defaults to the number of processors available to the JVM.
Two more threads parse JSON while a third resolves references in file order.

The launcher sets `-XX:MaxRAMPercentage=75`.
Set `JAVA_OPTS=-Xmx8g` to cap the heap at 8 GiB.
Large exports and proofs checked in parallel need more heap.

## Build and test

```sh
./mill __.compile
./mill __.test
./mill __.lintCheck
./mill conformance.run --strict "$PWD/tests"
```

`./mill __.lint` applies the linter's fixes and formats the sources.
See [style.md](style.md) for the Scala conventions and build settings.

The conformance runner starts a fresh checker process for each `.ndjson` file under `good/` or `bad/`.
It expects acceptance under `good/` and rejection under `bad/`.
Use `--strict` for the bundled regressions and in CI.
In strict mode, at least one file must match and every selected file must produce the expected verdict.
The runner asks scalean to print its verdict and checks it against the exit code.
The runner reports `NoVerdict` if the JVM exits before scalean finishes the check.

On three bundled files [Lean 4.36 gives a different verdict](design.md#differences-from-lean).

In December 2026, scalean accepted all 140 positive cases and rejected all 98 negative cases in the [Lean Kernel Arena](https://arena.lean-lang.org/) small test bundle.
The checker also accepted Lean 4.36 exports of `Init`, `Std` and Mathlib.
The Mathlib run used four checking threads and `JAVA_OPTS=-Xmx8g`.

To run the Arena tests, unpack the bundle and pass the directory containing `good/` and `bad/`.
The optional filter matches a substring of the relative path.
By default the runner divides the available processors among the concurrent checks.

```text
./mill conformance.run [--strict] <tests-dir> [path-filter]
```

In default mode, a completed run fails only for an incorrect acceptance or rejection.
The runner reports declines, crashes, timeouts and empty selections even when it exits successfully.

| Variable | Meaning | Default |
|---|---|---|
| `SCALEAN_TEST_TIMEOUT` | Seconds per file | 120 |
| `SCALEAN_TEST_WORKERS` | Files checked at once | 2 |
| `SCALEAN_JAVA_OPTS` | JVM options per process | `-XX:+UseParallelGC -XX:MaxRAMPercentage=40` |
| `SCALEAN_OPTS` | Extra checker options, such as `-j 4` | None |

## License

[Apache License 2.0](LICENSE)
