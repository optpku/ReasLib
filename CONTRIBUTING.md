# Contributing to ReasLib

We welcome reusable Lean definitions, lemmas, and theorems, as well as proof
fixes and documentation improvements.

## Lean toolchain

Base your work on the [branch for your Lean version](README.md#lean-versions).
The `lean-4.35` branch uses Lean 4.35.0. Use its [toolchain](lean-toolchain)
and [pinned Lake manifest](lake-manifest.json) for local checks and full builds.

## Add or update a module

- Before adding a declaration, check mathlib and ReasLib for existing results
  that you can reuse. [Search ReasLib](README.md#search-reaslib)
- Place changes in the relevant subject directory under `ReasLib/`. Follow
  nearby modules for names, imports, and documentation. Check that the
  corresponding subject entry and [ReasLib.lean](ReasLib.lean) both expose
  the result. List the dependencies you need in the module’s imports.
  Importing a subject entry from a module it exports creates a cycle.
- Reserve import-only files for `ReasLib.lean` and the subject entries it
  imports. Within a subject, import the modules that supply the results you
  need. See [the migration guide](docs/ModuleConsolidation.md) for old paths.
- Preserve existing author, copyright, and license notices. When adapting
  material, cite the upstream Lean source and the mathematical reference where
  applicable. Give distinct credit to Lean code authors and authors of the
  mathematical reference. [Attribution](ATTRIBUTION.md) · [Source notices](NOTICE)
- Keep a mathematical example or counterexample with the subject it illustrates.
  State the hypothesis it tests. Put checks of imports and proof dependencies
  under `scripts/` so that importing a subject does not run the test suite.

## Validate your changes

Run build commands from the repository root using the target branch's pinned
Lean toolchain. You can fetch the mathlib cache with `lake exe cache get` to
reduce compilation time. During development, build the modules you changed.
The command below builds the gradient descent module.

```sh
lake build +ReasLib.Optimization.Algorithms.GradientDescent.Descent
```

Before merging any change to Lean source or build configuration, a full build
must pass with the PR changes applied to the target branch.

```sh
lake build
```

If a full local build is impractical, report your focused checks in the PR so
a maintainer can run the full build before merging.

After a full build, [CheckReasLib.lean](scripts/CheckReasLib.lean) compares
the modules loaded by `import ReasLib` with the source tree. It flags
internal files with only imports, empty namespace blocks or simple local
setup such as `open`, `variable` and `set_option` commands. It checks that
ReasLib declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound` as axioms. It also looks up the Poincaré and Riemann hypothesis
results and checks examples using the Stacks Project filtration theorems.
The examples include ordinary real numerals and a zeta identity so that
instance conflicts across subjects are caught under the default search limit.

```sh
lake env lean --tstack=400000 scripts/CheckReasLib.lean
```

When changing results used by both Poincaré and RH, run the
[shared dependency check](scripts/CheckPoincareRHShared.lean). It traces
references through declaration types and proof terms, including private lemmas.

```sh
lake env lean --tstack=400000 scripts/CheckPoincareRHShared.lean
```

### Slurm with an AMD partition

On a cluster with a shared checkout, [build-amd.sh](scripts/build-amd.sh)
submits the compilation to compute nodes. Give it module names or paths
relative to the checkout. For a focused check during development, run

```sh
scripts/build-amd.sh ReasLib/Analysis/Fourier/Fejer.lean
```

When several modules change together, submit them in one command. Lake can
build independent modules in parallel and reuse their common dependencies.
Add `--then-full` to queue a full build that starts only when all the
selected targets pass.

```sh
scripts/build-amd.sh --then-full \
  ReasLib.CategoryTheory.Filtration.Strict \
  ReasLib.NumberTheory.LSeries.RiemannHypothesis \
  ReasLib.Geometry.DifferentialGeometry.Topology.ThreeManifold.Poincare
```

Use `scripts/build-amd.sh --full` to submit only the full build. The script
prints job IDs and log paths under `.lake/build-logs/`. Each job checks the
selected files and Lake configuration against their submission hashes. A full
job also checks the source tree for changes since submission. On a filesystem
that records timestamps in whole seconds, the script waits for the next
clock tick before submitting a full build or a pair of jobs.

The script allows one build at a time per checkout. Wait for the submitted
jobs to finish before editing or submitting another build. A focused build
checks the paths you list. Include a changed dependency in that list if
you need its content checked against the submission hash. Exit code 75
indicates a conflicting build, changed inputs or an unavailable filesystem
timestamp. Check the message before resubmitting.

Keep the build outputs from each checkout together. Mixing individual
`.olean` files from separate builds can invalidate downstream caches even
when the sources are identical. After moving a cache, verify the affected
modules with Lake before starting a full build.

## Open a pull request

Keep each PR focused on one mathematical topic or fix and target the branch
you used for development. Include the following in the PR description.

- The modules or declarations changed and the motivation for the change.
- The upstream source and attribution, where applicable.
- The validation commands and their results, including the full build result
  if you ran it.
