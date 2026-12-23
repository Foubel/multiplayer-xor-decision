# Reproducing the checks

Work from the directory containing this file. The reference environment is Linux x86-64, Python 3.12 with LZMA, Lean 4.35.0, Git, Bash, GNU coreutils and TeX Live. The scripts need Python 3.11 or newer. The exact toolchain, Lake dependency revisions and binary fingerprints are in [lean-toolchain](lean-toolchain), [lake-manifest.json](lake-manifest.json), [versions.txt](verification/versions.txt) and [tools.sha256](verification/tools.sha256). Binaries are external. Fingerprints depend on platform and build.

## 1. Inspect an unmodified distribution

~~~sh
./tests.sh
~~~

This checks the file inventories, examples, expansion oracle, compressed export, declaration records, axiom allowlist and root coverage. It reads a stream of about 601 MB after decompression. Structural inspection does not type-check terms. Checksums describe the supplied distribution. Regenerate them if changing a source or the article.

## 2. Replay the exported terms offline

Install the matching Lean release with leanchecker, con-ron and nanoda_bin available on PATH. The verification script requires the checker binaries and Python, with no Mathlib checkout. Allow at least 1 GB of temporary space and several GB of RAM.

~~~sh
python3 -B tools/verify_export.py --jobs 3
~~~

All three programs read the same decompressed stream. The script checks the configuration, process status, declaration count and printed theorem names. The full command-line options and logs are in [replay.log](verification/replay.log) and [terms](verification/terms). A separate release replay is recorded in [replay-release.log](verification/replay-release.log).

## 3. Rebuild the sources in a fresh directory

Use a Git checkout of Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679 with the eight pinned dependencies under its .lake/packages directory and compiled caches populated. Their exact commits are in [dependencies.txt](verification/dependencies.txt). Keep these checkouts available for the duration of the build. Upstream Git object stores and caches are shared read-only. The project is rebuilt from sources without existing project objects. The full command also requires leanexport. Use a new destination on a volume with several GB free.

~~~sh
export MATHLIB=/absolute/path/to/mathlib4
work=$(mktemp -d)
./rebuild.sh "$work/build"
python3 -B tools/inspect_terms.py "$work/build/logs/terms"
(cd "$work/build/logs" && sha256sum --quiet -c reports.sha256)
(cd "$work/build/project" && lake env lean --run tools/Decide.lean 1 2 2 01 0,1)
~~~

For elaboration, axiom checks and tests without the export tools, run the following command with a separate unused destination.

~~~sh
python3 -B tools/clean.py "$MATHLIB" "$work/basic" --jobs 3
~~~

The offline build rejects old local modules and inspects actual Lean import paths. It hashes the objects before and after the tests, including .ir.sig whenever a module has an .ir file. Compare the resulting objects.tsv with [the reference inventory](verification/objects.tsv) on the same platform. The build hashes cover resolved module components. The checker replay and source reconstruction address different trust questions.

## 4. Reference checks and limitations

The reference build contains 522 source modules and 5,586 distinct named public theorem roots. The transitive export contains 78,242 declaration records with only propext, Classical.choice and Quot.sound. See [the audit](verification/audit.log), [census](verification/census.log) and [axioms](verification/checks.log). The executable inspection visited 2,562 declarations including 39 primitives. Compiler, runtime and primitive correctness are outside this certificate.

The full baseline build predates a documentation-only change in CostRAMFiniteWires.lean. Historical timing and build digests in baseline-build.log and timing.tsv belong to that run. For release, the changed module and its 24 transitive dependents were recompiled against the clean baseline. [Revision hashes](verification/revision.log) list the previous and current object hashes. Tests, the root census, dependency graph, axiom checks, object inventory and export were rerun. The release version in Lake and its generator was aligned to 1.0.0. The export is byte-identical to the fully rebuilt baseline, with SHA-256 below.

~~~
980ddcfab59a859394971b7b78205544ed988e7632d500b3a964e05ffc9b3725
~~~

The [release tests](verification/revision-tests.log) cover 17 Lean tests in addition to the axiom check and 22 command-line cases. The CLI runs executable witness searches. The fixed-arity RAM at its full theoretical widths was not benchmarked end to end. The claims concern the specified tariff and formal machine semantics. See [the proof map](PROOF-MAP.md) for the scope of each theorem.

## 5. Build the article

Run `./paper.sh` with pdfLaTeX, Latin Modern and the standard LaTeX collections including titlesec, lastpage, xurl, bookmark, adjustbox and microtype. The script performs three passes in a temporary directory, disallows shell escape and rejects unresolved references or overfull boxes. The public source is a single TeX file. A different TeX distribution may produce a different PDF.
