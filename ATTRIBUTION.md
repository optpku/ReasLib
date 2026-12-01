# Attribution and licenses

## Project code

Project code is released under the **Apache License 2.0**, following the
license used by [mathlib](https://github.com/leanprover-community/mathlib4/blob/master/LICENSE). See [LICENSE](LICENSE). Existing copyright notices and
third-party terms are preserved; this license does not override rights or
licenses in third-party material.

## Formalization credits

Lean source files carry the following initial header credit:

- Authors: **Zichen Wang, Zaiwen Wen**

These credits do not imply that every proof is complete or replace existing
contributors. They will be supplemented with names according to actual
contributions. All original author notices and third-party terms remain in place.
Contributors should identify their statement, proof, and library work in their
Pull Requests so that the relevant file credits can be maintained.

## Source formalization contributors

The source records for the integrated textbook formalizations list:

- **Analysis II**: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma,
  Yi Yuan, Zichen Wang, Ziyu Wang and Zaiwen Wen.
- **First-Order Methods in Optimization**: Shu Miao, Zhiyan Wang, Suwan Wu,
  Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma and Zichen Wang.
- **Introduction to Real Analysis, Volume I**: Zichen Wang and Zaiwen Wen.

The Stacks formalization source lists Zichen Wang, Bohan Fang, Qizheng Yin and
Zaiwen Wen as main contributors; Chenyi Li, Wanli Ma and Ziyu Wang for
formalization; and Jiedong Jiang and Haodao Li for mathematics. Original source
file notices continue to identify individual contributions.

The Navier–Stokes modules and the associated inverse square root integral
lemmas adapt the OpenAI Lean formalization at revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. The source files identify their
upstream module paths. The upstream project uses the Apache License 2.0.
[OpenAI mathematical formalizations](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a)

## Mathematical source

The mathematical source is the [Stacks Project](https://stacks.math.columbia.edu/),
by Johan de Jong and the Stacks Project contributors. Source tags, comments, and
author notices are preserved in the imported Lean files.

The original Stacks Project text is distributed under the **GNU Free
Documentation License, version 1.2 or later**, with no invariant sections and no
front-cover or back-cover texts. See the upstream
[introduction](https://github.com/stacks/stacks-project/blob/master/introduction.tex)
and [COPYING](https://github.com/stacks/stacks-project/blob/master/COPYING).
Any excerpts from that text retain its license; the code license does not
relicense the mathematical source.

## Dependencies

Dependencies are referenced by the checked-in Lake files and are not vendored
here. They retain their own copyright and licenses:

- [Lean 4](https://github.com/leanprover/lean4)
- [mathlib](https://github.com/leanprover-community/mathlib4)
- [check_recall_tag](https://github.com/imathwy/check_recall_tag)

## Publication documentation references

The documentation organization was informed by established Lean projects:

- [FLT README](https://github.com/ImperialCollegeLondon/FLT)
- [FLT contribution guide](https://github.com/ImperialCollegeLondon/FLT/blob/main/CONTRIBUTING.md)
- [Sphere eversion](https://github.com/leanprover-community/sphere-eversion)
- [Mathlib contribution guide](https://leanprover-community.github.io/contribute/how-to-contribute.html)

Project-specific governance, automation, build badges, and completion claims from those projects are not implied for this repository.

## Schreier index formula

The modules under [SchreierRank](ReasLib/GroupTheory/FreeGroup/SchreierRank)
adapt the graph basis, Schreier covering, and index formula from
[Arthur742Ramos/KuroshSubgroupTheorem](https://github.com/Arthur742Ramos/KuroshSubgroupTheorem/tree/911707126c8b9bb0c764bf853008fe1053c0aad9)
under Apache License 2.0. The source modules were relocated and converted to
the Lean module system. The bridge from the finite Schreier basis to
`Group.rank` is local to ReasLib.
