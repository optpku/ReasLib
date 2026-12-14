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

## Cubical Sperner, Brouwer and Kakutani fixed-point theorems

The cubical Sperner lemma and the fixed-point proofs are adapted from
[harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838).
They retain their [MIT license](LICENSES/FixedPointTheorems.LICENSE).

## Lᵖ measure transport and Euclidean Sobolev spaces

The modules on comparable measures, extension by zero, and the Euclidean H¹
space are adapted from
[abenenson/rellich-kondrachov](https://github.com/abenenson/rellich-kondrachov/tree/70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23)
and retain their Apache 2.0 license and original author notices.

## PrimeNumberTheoremAnd

Mathematical modules are adapted from [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0). Upstream author notices and applicable terms are retained.

## differential_geometry

Mathematical modules are adapted from [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry/tree/788efe97894474c032de6dfb1289d515f613d15a). Upstream author notices and applicable terms are retained.

## Irrationality of ζ(3)

The shifted Legendre polynomial lemmas are adapted from
[ahhwuhu/zeta_3_irrational](https://github.com/ahhwuhu/zeta_3_irrational/tree/e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1)
by Junqi Liu and Jujian Zhang. They retain the source’s Apache 2.0 terms.

## strongpnt

Mathematical modules are adapted from [math-inc/strongpnt](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69). Upstream author notices and applicable terms are retained.

## Riemann hypothesis and Dirichlet L-functions

[GRH compact](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
is integrated into ReasLib by mathematical subject. Two names were changed to resolve collisions.
See the [public statements](ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean).
The proof is Levent Alpöge’s, with Claude. Copyright 2026 Anthropic, PBC.
See [notice](LICENSES/GRH/NOTICE), [license](LICENSES/GRH/LICENSE) and [Mathlib credits](LICENSES/GRH/ATTRIBUTION.md).
Import `ReasLib` for the five public
theorems and the implication `DirichletLZerosOnLine.primitive`.
