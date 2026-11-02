---
name: reaslib-contributing
description: Prepare or review a contribution to the ReasLib Lean theorem library, including mathematical sources, reusable modules, attribution, validation, and a pull request handoff.
---

# ReasLib Contributing

Help contributors prepare a focused, reviewable change to ReasLib. The same
steps are useful for people and coding agents.

## Identify the contribution

Start from the current `main` branch of [optpku/ReasLib](https://github.com/optpku/ReasLib)
and create a working branch in your fork. Identify the declarations and source
modules involved, search the existing library and mathlib for related results,
and preserve unrelated work. Follow the repository's existing module layout and
naming conventions. Use the exact versions in `lean-toolchain` and
`lake-manifest.json`; do not silently change dependencies.

## Develop the change

- Place reusable mathematical interfaces and proofs in the appropriate
  `ReasLib/` modules. Keep textbook-specific material in its `Books/` tree and
  Stacks source correspondence in `stacks_project/` where applicable.
- Preserve existing copyright, license, and author notices. Identify the actual
  code contributors separately from textbook or paper authors, and record the
  relevant mathematical source and version where appropriate. Do not invent
  authorship or remove upstream attribution.
- When adding or moving a reusable module, update its imports and
  `ReasLib.lean` as needed. Check for missing modules, import cycles, name
  collisions, and downstream compatibility.
- State accurately whether proofs are complete. Report any added or remaining
  `sorry` or `admit` in the affected scope; compilation alone does not establish
  statements with placeholders.

## Validate and submit

Use the pinned toolchain to check changed Lean modules and affected consumers.
For example, after dependencies are available, run from the repository root:

```bash
lake env lean ReasLib/Path/To/ChangedModule.lean
```

Replace the example path with an actual changed module. Validate the unified
entry and relevant tests when affected; use a broader build only when needed and
appropriate for the available resources. Review `git diff` for unintended
changes, generated files, and removed notices.

Open a pull request against `main` describing the mathematical change, sources
and attribution, compatibility impact, commands run and their results, and any
unfinished proofs or checks. Do not claim a check passed if it was not run.
Agents should follow the user's authorization for commits, pushes, and pull
requests.
