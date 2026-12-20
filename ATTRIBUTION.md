# Attribution and licenses

## Project code

Project code is released under the **Apache License 2.0**, following the
license used by [mathlib](https://github.com/leanprover-community/mathlib4/blob/master/LICENSE). See [LICENSE](LICENSE). Existing copyright notices and
third-party terms are preserved; this license does not override rights or
licenses in third-party material.

## Formalization credits

File headers preserve the original author, copyright, and license notices.
Many ReasLib files credit **Zichen Wang and Zaiwen Wen**. Shared entry points
may credit **ReasLib contributors** for integration and maintenance.

A source link identifies a Lean repository from which material was adapted.
An integration reference identifies a related development that motivated
the module or used its results. Project credits acknowledge a contribution
to a family of modules. A ReasLib project link identifies the local codebase
when the file has no separately documented source. Mathematical references
identify the source of the mathematics. Contributors should record the
specific source and their own changes when moving a proof between modules.

## Source formalization contributors

The source records for the integrated textbook formalizations list:

- **Analysis II**: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma,
  Yi Yuan, Zichen Wang, Ziyu Wang and Zaiwen Wen.
- **First-Order Methods in Optimization**: Shu Miao, Zhiyan Wang, Suwan Wu,
  Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma and Zichen Wang.
- **Introduction to Real Analysis, Volume I**: Zichen Wang and Zaiwen Wen.

The earlier ReasLib Stacks credits list Zichen Wang, Bohan Fang, Qizheng Yin and
Zaiwen Wen as main contributors; Chenyi Li, Wanli Ma and Ziyu Wang for
formalization; and Jiedong Jiang and Haodao Li for mathematics. Original source
file notices continue to identify individual contributions.

## Stacks Project and StacksCore

The Lean integration covers the 445 source modules in
[AxiomMath/Stacks, StacksCore](https://github.com/AxiomMath/Stacks/tree/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksCore).
It reuses existing ReasLib and Mathlib results where the interfaces agree.
The [source index](docs/StacksCore.tsv) gives the corresponding modules
and lists any additional locations used to register Stacks tags.
The [source license](LICENSES/Stacks.LICENSE) accompanies the adapted code.
Other parts of the upstream Stacks repository have their own scope.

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

## Other Lean sources and project credits

See [ReasBook](https://github.com/optpku/ReasBook) and its
[license](LICENSES/ReasBook.LICENSE) for the textbook project identified in
[NOTICE](NOTICE). The integer programming formalization also credits
[TropicalFatFish/ReasBook-integer-programming](https://github.com/TropicalFatFish/ReasBook-integer-programming).

Individual files identify the following Lean sources. A credit can apply to
part of a file, including a lemma shared across subjects.

- [Optlib](https://github.com/optsuite/optlib) ([notice](LICENSES/Optlib.NOTICE))
- [DFP_wolfe_local](https://github.com/imathwy/DFP_wolfe_local)
- [MatDecompFormal](https://github.com/wl-ma/MatDecompFormal)
- [lean-stat-learning-theory](https://github.com/YuanheZ/lean-stat-learning-theory)
- [fixed-point-iterations-in-lean](https://github.com/TTony2019/fixed-point-iterations-in-lean)
- [rl-theory-in-lean](https://github.com/ShangtongZhang/rl-theory-in-lean)
  ([MIT license](LICENSES/LeanRLTheory.LICENSE))
- [EllipticCurves](https://github.com/MichaelStollBayreuth/EllipticCurves)
- [fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem)

## Navier–Stokes equations

The [Navier–Stokes formalizations](ReasLib/Analysis/FluidMechanics/NavierStokes)
draw on [openai/math](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI)
under its [Apache 2.0 license](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/LICENSE).
Supporting results also appear in other subjects, including
[finite jet evaluation](ReasLib/Analysis/Calculus/ContDiff/JetEvaluation.lean).

## Dependencies

Dependencies are referenced by the checked-in Lake files and are not vendored
here. They retain their own copyright and licenses:

- [Lean 4](https://github.com/leanprover/lean4)
- [mathlib](https://github.com/leanprover-community/mathlib4)
- [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect)
- [PrimeCert](https://github.com/b-mehta/PrimeCert)
- [LeanCert](https://github.com/alerad/leancert)

Earlier manifests also listed [check_recall_tag](https://github.com/imathwy/check_recall_tag)
for tagging individual commands. The current library uses declaration-level
Stacks tags and builds without this extension.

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

The former paths under `ReasLib.NumberTheory.PrimeNumberTheoremAnd.Unused`
have been retired. The analysis modules below contain the mathematics and source credits.
The [import ledger](docs/ImportMoves.tsv) lists the dependencies of each former path.

| Former name under `Unused` | Current owner |
|---|---|
| `Fejer_I_know_this_is_dirty_but_it_typechecks` | [`ReasLib.Analysis.Fourier.Fejer`](ReasLib/Analysis/Fourier/Fejer.lean) |
| `Hardy_Tauberian_theorem` | [`ReasLib.Analysis.Tauberian.Hardy`](ReasLib/Analysis/Tauberian/Hardy.lean) |
| `MyMV_A3a` | [`ReasLib.Analysis.BoundedVariation.RiemannStieltjes`](ReasLib/Analysis/BoundedVariation/RiemannStieltjes.lean) |

## differential_geometry

Mathematical modules are adapted from [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry/tree/788efe97894474c032de6dfb1289d515f613d15a). Upstream author notices and applicable terms are retained.

## Irrationality of ζ(3)

The shifted Legendre polynomial lemmas are adapted from
[ahhwuhu/zeta_3_irrational](https://github.com/ahhwuhu/zeta_3_irrational/tree/e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1)
by Junqi Liu and Jujian Zhang. They retain the source’s Apache 2.0 terms.

## strongpnt

Mathematical modules are adapted from [math-inc/strongpnt](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69). Upstream author notices and applicable terms are retained.

The current `MellinContour`, `MellinContourBounds` and `SmoothedChebyshev`
modules cite this project as an integration reference.
[`PrimeNumberTheoremAnd.StrongPNT`](ReasLib/NumberTheory/PrimeNumberTheoremAnd/StrongPNT.lean)
credits [PrimeNumberTheoremAnd](#primenumbertheoremand).

In [the Mertens modules](ReasLib/NumberTheory/PrimeCounting/Mertens),
`First`, `Constants` and `Product` credit PrimeNumberTheoremAnd as a source.
`Second` cites it as an integration reference.

## Riemann hypothesis and Dirichlet L-functions

[GRH compact](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
is integrated into ReasLib by mathematical subject. Two names were changed to resolve collisions.
See the [public statements](ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean).
The proof is Levent Alpöge’s, with Claude. Copyright 2026 Anthropic, PBC.
See [notice](LICENSES/GRH/NOTICE), [license](LICENSES/GRH/LICENSE) and [Mathlib credits](LICENSES/GRH/ATTRIBUTION.md).
The paths in the upstream notice refer to the compact edition.
Import `ReasLib` for the five results named in
[the upstream main file](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean),
the [implication `DirichletLZerosOnLine.primitive`](ReasLib/NumberTheory/LSeries/DirichletZeros.lean)
and the additional consequence `riemannXi_eq_zero_re`.

## Poincaré conjecture and Ricci flow

The [topological and smooth statements](ReasLib/Geometry/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean)
and their geometric development draw on
[DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/tree/788efe97894474c032de6dfb1289d515f613d15a).
ReasLib adapts the module paths and shares analytic results across the
Ricci-flow, number-theory, and other developments.

See the [upstream notice](LICENSES/DifferentialGeometry/NOTICE) and
[license](LICENSES/DifferentialGeometry/LICENSE). The six subdirectories in
[LICENSES/DifferentialGeometry](LICENSES/DifferentialGeometry) preserve the
license and modification notes from the corresponding
[external developments](https://github.com/qinz1yang/differential-geometry/tree/788efe97894474c032de6dfb1289d515f613d15a/DifferentialGeometry/External).
Paths in those upstream notes refer to the pinned upstream tree.

The source files and modification notes also credit these upstream projects.

- Canonical topology draws on `canonical-topology/Poincare` and [plby/HopfProblem](https://github.com/plby/HopfProblem).
- Surface classification draws on [mccorvie/classification-of-surfaces](https://github.com/mccorvie/classification-of-surfaces) and Steven Sivek’s [TopologicalManifolds](https://github.com/stevensivek/TopologicalManifolds/tree/05f80330d5a41b05376ae90eb8aa32c0166721db).
- The elliptic regularity files credit [scottnarmstrong/DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi).
- The Riemann mapping files credit Yury Kudryashov’s [mathlib4 development](https://github.com/urkud/mathlib4/tree/d43061d911b1aeae0788591da437a3b115098962).
- The Schoenflies files credit [alonamaloh/schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean).
- The Morse, Sard, and local flatness files credit [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti).
