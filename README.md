# ReasLib

English | [简体中文](README.zh-CN.md)

ReasLib is a Lean library of reusable mathematical definitions and results, developed from formalized mathematics and integrated with the Lean formalization of the [Stacks Project](https://github.com/optpku/stacks). It includes analysis, optimization, algebra, topology, and algebraic geometry.

The repository also retains integrated textbook source files in `Books/` and source-facing Stacks files in `stacks_project/`. Reusable library modules live in `ReasLib/`.

## Current status

- Lean: **4.32.0**, pinned in [lean-toolchain](lean-toolchain).
- mathlib: revision `81a5d257c8e410db227a6665ed08f64fea08e997`, pinned in [lakefile.lean](lakefile.lean).
- The Stacks integration includes **unfinished proofs**. Compilation of a module containing `sorry` does not establish the affected statements. Consult the source before relying on a result.

## Using the library

Import a specific module to keep dependencies narrow, for example:

```lean
import ReasLib.Optimization
```

The existing Stacks integration entry point imports the registered public subject modules:

```lean
import ReasLibStacks
```

Browse [ReasLib/](ReasLib/) for mathematical modules, including [optimization](ReasLib/Optimization/) and [analysis](ReasLib/Analysis/). The [optimization guide](docs/algorithms.md) and [subdifferential guide](docs/subdifferential.md) describe selected interfaces. [ReasLib.lean](ReasLib.lean) provides the existing ReasLib entry point.

## Source material

- [ReasBook](https://github.com/optpku/ReasBook): integrated textbook formalizations are in [Books/](Books/). The original source revision is recorded in [NOTICE](NOTICE).
- [optpku/stacks](https://github.com/optpku/stacks): integrated source, public modules and source-facing references. See [Stacks source information](docs/stacks/README.md) and [attribution](ATTRIBUTION.md).
- [Optlib integration](OPTLIB_MERGE.md): optimization library integration and provenance.

Formalized source material may be modified to integrate with the library. Its original authorship and applicable notices remain in place.

## License

Project code is licensed under [Apache License 2.0](LICENSE). Imported material retains its applicable attribution and license terms; see [NOTICE](NOTICE), [ATTRIBUTION.md](ATTRIBUTION.md), and [LICENSES/](LICENSES/). The original Stacks Project text has separate terms described in the attribution file.
