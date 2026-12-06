# Contributing to ReasLib

We welcome reusable Lean definitions, lemmas, and theorems, as well as proof
fixes and documentation improvements.

## Choose the target branch

Choose the branch that matches your Lean version and base your work on it.
Check the `lean-toolchain` file on that branch for the exact version.
[Supported Lean versions](README.md#lean-versions)

## Add or update a module

- Before adding a declaration, check mathlib and ReasLib for existing results
  that you can reuse. [Search ReasLib](README.md#search-reaslib)
- Place changes in the relevant subject directory under `ReasLib/`. Follow
  nearby modules for names, imports, and documentation. If your change affects
  the public entry point, check its exports. [ReasLib.lean](ReasLib.lean)
- Preserve existing author, copyright, and license notices. When adapting
  material, cite the upstream Lean source and the mathematical reference where
  applicable. Give distinct credit to Lean code authors and authors of the
  mathematical reference. [Attribution](ATTRIBUTION.md) · [Source notices](NOTICE)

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

## Open a pull request

Keep each PR focused on one mathematical topic or fix and target the branch
you used for development. Include the following in the PR description.

- The modules or declarations changed and the motivation for the change.
- The upstream source and attribution, where applicable.
- The validation commands and their results, including the full build result
  if you ran it.
