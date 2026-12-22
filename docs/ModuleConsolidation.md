# Import path migration for Lean 4.35

The root and all 31 subject and support entries keep their module names.
If a name no longer resolves, look up its
[current declaration and import](#public-declaration-changes).
For a retired direct import, find its full name in the
[import ledger](ImportMoves.tsv). The ledger covers 16,978 paths, including
[two retired private helpers](#restriction-of-scalars-on-chain-dgas) and
85 further files whose declarations now have shared implementations.
The first 16,891 retired files included 11,569
with imports and comments alone, 3,518 with empty namespace blocks and
1,804 with local setup. The `source_repositories` column preserves the
repositories credited by each file.

Among the files with local setup, 101 declared notation for use within
the file. Lean generated 521 private definitions for this notation.
These parser definitions disappeared with their files. The other 16,790
retired files contributed no compiled constants. That import cleanup preserved all
mathematical declarations. A client that inspected parser metadata or opened an empty
namespace may need to drop the old reference.

In a Lean module, replace a public import with `public import` for every
name in `replacements`. Use ordinary `import` for `private_imports`.
For a private import use ordinary imports throughout. In a file without
a `module` header use ordinary imports. Each cell lists space-separated
module names. A path can expand to several modules, including dependencies
outside ReasLib. The replacement list describes imports, while a declaration
still belongs to the module that defines it.

For example, the old `ReasLib.Algebra.Amitsur.Acyclic` route expands to

```lean
import ReasLib.Algebra.Amitsur.Complex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
```

## Changes since `1b3ad10`

### Public declaration changes

Use the old fully qualified name to find the current declaration.

```sh
python3 scripts/resolve_import.py --declaration hardy_tauberian_theorem
python3 scripts/resolve_import.py --declaration PrimeSpectrum.mem_V
python3 scripts/resolve_import.py --declaration ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Descent.finSucc4_2
```

For example, replace `hardy_tauberian_theorem` with `hardy_tauberian` in
`ReasLib.Analysis.Tauberian.Hardy`. For `PrimeSpectrum.mem_V`, use
`PrimeSpectrum.mem_zeroLocus` and reverse the order of the prime ideal and
the subset.

The command prints six tab-separated fields in order. These are the current
source path, current module, current name, kind of change, argument notes
and old module. Append the old module or source path to narrow the search.
A missing entry returns status 1. Import the reported current module when
using a narrow import. If the old module has also disappeared, run the
ordinary import lookup to find its other dependencies.

The [public declaration table](CanonicalDeclarations.tsv) records 5,415
changes in this round, covering 4,975 distinct retired names and
426 names with a change of module. A name may have been defined
in several modules. Its old module and name identify a row. Each row points
to one implementation and records fingerprints of both compiled types.

| Change | Rows | How to update a call |
| --- | ---: | --- |
| `reuse` | 3,095 | Use the current name and check any named arguments. |
| `specialize` | 1,893 | Apply the recorded argument order, instance choice or proof step. |
| `move` | 427 | Keep the name, import the shared module and check the binders. |

3,132 rows include argument notes. Parentheses mark explicit parameters,
braces mark implicit ones and brackets mark instances. An arrow gives
the old and new binders. A dash means that no adjustment is recorded.
The former name is no longer available after a replacement.

### Direct imports for migrated declarations

The second field of the declaration lookup gives the module to import.
For the 16 changes below, the former module or its public replacement
imports no longer reach the new definition. Add the listed import unless
another import already provides it.

| Module to import | Previous names |
| --- | --- |
| `ReasLib.Algebra.BigOperators.Tuple` | `DifferentialGeometry.Tensor.SlotAlgebra.sum_rotate4_two` |
| `ReasLib.Algebra.Group.Action.NatInt` | `instAddActionNatInt_reasLib` |
| `ReasLib.AlgebraicGeometry.AlgebraicSpace.OverSelf` | `AlgebraicGeometry.AlgebraicStack.Isom.selfSpace`, `AlgebraicGeometry.GLFixOne.base`, `AlgebraicGeometry.GLFixOne.base_eq`, `AlgebraicGeometry.NonseparatedAlgebraization.spaceB` |
| `ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic` | `CechCrisCover.restriction` |
| `ReasLib.Analysis.Fourier.Bilateral` | `DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.instFactLtRealOfNat_reasLib` |
| `ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback` | `CategoryTheory.BasedCategory.PseudoPullback.CostructuredArrow.cartesianOfHomLift` |
| `ReasLib.Dynamics.Ergodic.AddCircleMixing` | `UnitAddCircle.not_stronglyMixing_add_right_of_irrational` |
| `ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Family.Metric` | `DifferentialGeometry.PDE.RicciFlow.smoothRiemannianMetricToInfty` |
| `ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionIffContinuous` | `DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve.product_solution_iff_of_frontiers` |
| `ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedLength.TerminalDomain` | `DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.ancientTimeInterval_terminal_lInjDomain_eq_empty` |
| `ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.MiddleStep` | `DifferentialGeometry.Topology.middle_target` |
| `ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Strip.Existence` | `DifferentialGeometry.Topology.exists_morseStrip_proof` |
| `ReasLib.Optimization.DFP.TwoPhaseControls.FrameAngleJet` | `DFP.TwoLeg.slowGraphFrameAngleRemainder_viaSlope` |

For 2 more changes the dependency is present through a private
import. Code using only public imports should import the module directly.

| Module to import | Previous names |
| --- | --- |
| `Mathlib.Data.EReal.BigOperators` | `ereal_coe_sum` |
| `ReasLib.Data.EReal.PositiveScaling` | `ereal_mul_inv_smul` |

### Calls with the same name

The [argument table](DeclarationArguments.tsv) covers public declarations
that kept their module and name. The same `--declaration` command reports
these with the change `arguments`. Both tables record Lean parameter names,
so a name inside brackets can also be used as a named argument.

For example, `separableSum_proper g (hf_proper := hg)` supplies the
properness of each summand directly. If that evidence is available as an
instance, use `separableSum_proper g`. One proof now supports both calls.
In a [termwise finite free complex](../ReasLib/Algebra/Homology/HomologicalComplex/Termwise.lean),
`hK.free i` and `hK.finite i` still work. Instance search uses those same
two proofs. The Stacks tag `064Q` retains both the original component
notes and the instance notes.

For the [second pullback projection](../ReasLib/AlgebraicGeometry/Scheme/Morphism/FinitePresentation/Operations.lean),
use `hf.pullback_snd g` with `hf : FinitePresentation f`. Both
`AlgebraicGeometry.Scheme.Hom.finitePresentation_pullback_snd` and
`AlgebraicGeometry.Scheme.Hom.instFinitePresentationPullbackSnd` resolve to
`AlgebraicGeometry.Scheme.Hom.FinitePresentation.pullback_snd`. The proof
of finite presentation comes before `g` in a fully explicit application.

### Replacements and specializations

For `IsLocalMin.gradient_eq_zero`, the module
`ReasLib.Analysis.Calculus.Gradient.Optimality` takes the function implicitly.
Write `hmin.gradient_eq_zero` or pass `(f := J) (xStar := fStar) hmin`.
For dimensions of `EuclideanSpace ℝ (Fin n)`, use
`open scoped EuclideanSpace` in the relevant section. A smooth manifold
already provides the order 1 and order 2 instances through Mathlib.
For the successor of the smoothness order, enable
`DifferentialGeometry.isManifold_infty_add_one_of_smooth` with
`attribute [local instance]` where needed.

Two changes to named arguments keep the original name and module.
[`Matrix.rowAddMatrix_eq_transvection`](../ReasLib/LinearAlgebra/Matrix/RowOperations.lean)
now works over a commutative ring. An existing call
`Matrix.rowAddMatrix_eq_transvection i j c hij` still works for `c : ℤ`.
If you used `@` to supply every parameter, the coefficient ring and its
instance now precede `n`. You can specify `(R := ℤ)` in a regular call.

In [Perelman's functional](../ReasLib/Geometry/DifferentialGeometry/Analysis/Integration/Entropy/Perelman/F/Functional.lean),
`DifferentialGeometry.Analysis.Entropy.Perelman.fFunctionalBracket`
now takes `(potentialTerm := f)` in place of `(gradPotentialNormSq := f)`.
The scalar curvature still comes first. The same pointwise sum accepts
the squared gradient norm, the Laplacian or the two first variations.

For filtered objects indexed by `ℤᵒᵖ`, the additive instance for `grGraded`
lives in [Functors](../ReasLib/CategoryTheory/Filtration/Functors.lean).
[GradedStrict](../ReasLib/CategoryTheory/Filtration/GradedStrict.lean)
imports that definition. The original Stacks citations remain in the
[tag table](StacksTags.tsv).

The [shared chart extension](../ReasLib/Geometry/DifferentialGeometry/Analysis/Sobolev/Chart/SmoothExtension.lean)
illustrates a specialization. The zero extension of a scalar function,
its support bound and smoothness now use one construction on a real normed
space. For the first derivative bound, use
`DifferentialGeometry.Analysis.Sobolev.Chart.smoothExtensionScalar_iteratedFDeriv_bound`
at order 1.

### Shared constructions

For a [pointed flow](../ReasLib/Geometry/DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Foundations/Defs.lean)
`F`, use `F.topology`, `F.inhabited` and `F.borelSpace` on its manifold.
For a boundaryless model, the [local connectedness theorems](../ReasLib/Geometry/DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Foundations/Topology.lean)
apply on an arbitrary time interval. Use `F.locallyPathConnected` and
`F.semilocallySimplyConnected` directly, or enable the relevant result
inside a section. For instance, after opening
`DifferentialGeometry.CheegerGromovCompactness`, write
`attribute [local instance] PointedFlowData.topology PointedFlowData.locallyPathConnected`.

To work with Borel sets on `F.M`, enable `PointedFlowData.topology` and
`PointedFlowData.borelSpace` in the section. The latter supplies the
measurable space. Use [`BorelSpace.of_borel F.M`](../ReasLib/MeasureTheory/Measure/BorelSpace.lean)
for the proof that this is the Borel σ-algebra. Only enable the proof
as a local instance where needed.

Open `DifferentialGeometry.Geometry.Riemannian.Topology` to work with
universal covers. For a path-connected space `X` with a chosen base point
given by `Inhabited X`, [`UniversalCover.proj_surjective x`](../ReasLib/Geometry/DifferentialGeometry/Topology/Covering/UniversalCover/Basic.lean)
gives a point above `x`. For a diffeomorphism `e` from a model manifold
to the universal cover, [`UniversalCover.proj_comp_localDiffeo e`](../ReasLib/Geometry/DifferentialGeometry/Topology/Covering/UniversalCover/LocalDiffeomorph.lean)
proves that `fun x => UniversalCover.proj (e x)` is a local diffeomorphism.
The [sphere quotient](../ReasLib/Geometry/DifferentialGeometry/Geometry/Metric/Sphere/Quotient/Cover.lean)
uses the two results separately. The [cylinder classification](../ReasLib/Geometry/DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/Cylinders/Classification.lean)
uses only the second.

For [pointed convergence maps](../ReasLib/Geometry/DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Maps.lean)
`Φ`, apply `Φ.sigmaCompactSource k` or `Φ.sigmaCompactTarget k`.
These results establish σ-compactness using openness of the
corresponding set. The original versions that accept a separate proof
of σ-compactness still work without a finite dimension assumption.

Use [`Fin.StrictUpperTriangle n`](../ReasLib/Data/Fin/Triangle.lean) for
a pair of finite indices `i < j`. Job pairs, distinct rows in a block
design and tensor slots share the projections `p.fst`, `p.snd` and the
bound `p.two_le`. With the diagonal included, use `Fin.UpperTriangle n`,
as in the random matrix estimates and the universal triangular matrix.

For directed edges use [`Fin.DirectedPair n`](../ReasLib/Data/Fin/DirectedPair.lean).
The scheduling and traveling salesman models use its `tail` and `head`.
In [network flow](../ReasLib/Optimization/NetworkFlow.lean), the endpoint
map specifies the direction. For example, the conservation equation is
`flowAt head x v = flowAt tail x v`. Use `arcsAt` and `arcCountAt` with
the same choice of endpoint. The [sum over all vertices](../ReasLib/Optimization/NetworkFlow/Circulation.lean)
can be evaluated using `NetworkFlow.sum_flowAt head x` or
`NetworkFlow.sum_flowAt tail x`. Both give the sum of `x` over all arcs.

For [least-change quasi-Newton updates](../ReasLib/Optimization/QuasiNewton/LeastChange.lean),
`QuasiNewton.IsLeastChangeUpdate δ B B' s y` expresses the Hessian update.
Exchange the step and gradient difference for the inverse update,
`QuasiNewton.IsLeastChangeUpdate δ H H' y s`. In either case use
`h.secantEquation_apply` to obtain the matrix-vector equation.

Both blocks of ADMM use [`admm_subproblem h A y`](../ReasLib/Optimization/Problems/ADMM/Optimality.lean)
with their own objective and constraint map. In Euclidean space
[`ADMM.mem_subproblem_iff`](../ReasLib/Optimization/Problems/ADMM/EuclideanOptimality.lean)
converts minimization to a subgradient condition for either block.
Similarly, [`lagrangeNewtonTrial`](../ReasLib/Optimization/EqualityConstrained/LagrangeNewton.lean)
computes a trial value for either a point or a multiplier.

The [symmetric matrix space](../ReasLib/Analysis/Matrix/SymmetricSpace.lean)
contains the rank-one matrix `RealSymmetricMatrixSpace.rankOne u`.
Indicator vectors give correlation vertices. Arbitrary real vectors
provide the rank-one tests for the positive semidefinite cone.

For a finite index type, [`Matrix.coordinateProj R i`](../ReasLib/LinearAlgebra/Matrix/CoordinateProj.lean)
selects one coordinate over a semiring. In the max-cut problem, its trace
pairing gives one diagonal entry. In a linear flow, the same projection
is idempotent. For an integer row acting on a real vector, both a binary
objective and a split inequality use [`Int.realDotProduct`](../ReasLib/LinearAlgebra/Matrix/IntRealDotProduct.lean).

The alternating flow, rapid forcing and transport models share the
[smooth transition](../ReasLib/Analysis/FluidMechanics/NavierStokes/Support/TransitionClock.lean)
`OAI.transitionClock t`. Use `OAI.transitionClock.zero ht` for `t ≤ 1 / 4`
and `OAI.transitionClock.one ht` for `3 / 4 ≤ t`.

The primitive [`intervalIntegral.fromZero f`](../ReasLib/MeasureTheory/Integral/FromZero.lean)
supports normed vector spaces. Its increment formula is used to construct
a Stieltjes measure and its derivative formula is used for a change of time.
The [reciprocal square root](../ReasLib/Analysis/SpecialFunctions/Pow/InvSqrt.lean)
has a power formula for singular integration and a monotonicity bound
for the radius of a canonical neighborhood.

In topology, [`Set.subspaceIntersection A B`](../ReasLib/Data/Set/SubspaceIntersection.lean)
is the subset of `B` cut out by `A`. This operation serves deformation
retracts, selected objects of fundamental groupoids and carriers of chains.
The [interior charts of a connected sum](../ReasLib/Geometry/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/InteriorChart.lean)
share their source, coordinate map, continuity and openness proofs.
The maps into the quotient still use the injection for the chosen side.

For a family of schemes over `T`, use
[`Scheme.coveringPointMap`](../ReasLib/AlgebraicGeometry/Scheme/Cover/FamilyPointMap.lean).
The map sends a point with its family index to its image in `T`.
`Scheme.surjective_coveringPointMap_iff` translates surjectivity into the
pointwise covering condition. The fppf, smooth and syntomic definitions
each supply their own condition on the morphisms.

The tensor, symmetric and exterior algebras and the symmetric and exterior
powers all use the [same module presheaf operations](../ReasLib/Algebra/Category/ModuleCat/Presheaf/CommRing.lean).
Write `PresheafOfModules.sectionObj 𝒪 F U` for sections at `U`.
For `i : U ⟶ V`, `PresheafOfModules.sectionRestriction 𝒪 F i`
views the sections at `V` as a module over the ring at `U`.
For `f : F ⟶ G`, use Mathlib's `PresheafOfModules.Hom.app` directly.
Write `f.app U` in place of any of the five `homApp` abbreviations.
A [map of quasi-coherent modules](../ReasLib/AlgebraicGeometry/Scheme/QuasiCoherentAlgebra/Symmetric/Lift.lean)
uses `f.val.app U` for the underlying presheaf map.

On the [small étale site](../ReasLib/AlgebraicGeometry/AlgebraicSpace/EtaleSite/WeakSheafification.lean)
of an algebraic space `X`, open `AlgebraicGeometry.AlgebraicSpace` and use
`smallEtaleTopology_hasWeakSheafify_commRingCat_succ X` for rings or
`smallEtaleTopology_wEqualsLocallyBijective_addCommGrpCat X` for the
criterion on abelian groups. The ring proof constructs the adjunction
using `plusPlusAdjunction`. The shared file exports these as theorems.
[Extension by zero](../ReasLib/AlgebraicGeometry/AlgebraicSpace/EtaleSite/ExtensionByZero.lean)
registers both as instances and
[cotangent transitivity](../ReasLib/AlgebraicGeometry/AlgebraicSpace/CotangentComplex/Transitivity.lean)
registers the ring instance at its former point of use.

For a [cofiltered refinement target](../ReasLib/CategoryTheory/Sites/Point/Refinement/Saturation/Target/Basic.lean)
`T`, use `T.presheafFiberHasColimits` or `inferInstance`. The structure
field now supplies the instance directly. To pass the target by name,
use `(self := T)` in place of `(T := T)`.

For affine charts, [`Scheme.affineSpaceOfRing n R`](../ReasLib/AlgebraicGeometry/AffineSpace/OverRing.lean)
uses [`Fin.Lift n`](../ReasLib/Data/Fin/Lift.lean) to place the coordinates in
the universe of the ring. The local Noetherian instance works in every finite
dimension over a Noetherian ring. For proofs using `Polynomial R` as their
coordinate ring, [`Scheme.polynomialLine R`](../ReasLib/AlgebraicGeometry/AffineSpace/PolynomialLine.lean)
has projection `Scheme.polynomialLineProjection R` and power map
`Scheme.polynomialLinePower R n`. These coordinate presentations have
different definitions, even in dimension one.

[`AlgebraicSpace.overSelf S`](../ReasLib/AlgebraicGeometry/AlgebraicSpace/OverSelf.lean)
represents the identity over any base scheme. Given `T : Over S`, use
`AlgebraicSpace.asOverSelf T` for the induced map of algebraic spaces.
The base [`Scheme.specULiftZ`](../ReasLib/AlgebraicGeometry/Scheme/SpecInt.lean)
uses lifted integers. Keep `Spec (.of ℤ)` when a proof uses the unlifted ring.

In crystalline cohomology, the squared origin and affine space use
[`Crystalline.padicBase p`](../ReasLib/AlgebraicGeometry/Crystalline/PadicBase.lean)
and `Crystalline.padicBaseStructure p`. For a morphism of ringed spaces,
[`RingedSpace.pullbackCoefficients f`](../ReasLib/AlgebraicGeometry/RingedSpace/PullbackCoefficients.lean)
is the coefficient sheaf shared by the de Rham and cotangent complexes.
Its structure map is `RingedSpace.Hom.inverseImageStructureSheafHomComm f`.

Both edges of the étale Künneth morphism use
[`Adjunction.rightMapOfFactorization`](../ReasLib/CategoryTheory/Adjunction/Factorization.lean).
For `L ⊣ R`, `F ⊣ G` and a comparison `L ⟶ F ⋙ P`, it gives a morphism
`G.obj X ⟶ R.obj (P.obj X)`. The construction works in arbitrary categories.

In the cotangent complex and the Lichtenbaum–Schlessinger construction,
[`CommRingCat.Under.ofAlgebra A B`](../ReasLib/Algebra/Category/CommRingCat/Under/Algebra.lean)
packages the same structure map `A → B`. For derived tensor products and
relative diagrams, use
[`ModuleCat.alignedDerivedCategory A`](../ReasLib/Algebra/Homology/DerivedCategory/ModuleCat.lean)
when the modules and the coefficient ring have the same universe.
The cochain homotopy category is `ModuleCat.alignedHomotopyCategory A`.
For each edge of a pushout, pass its algebra map to `ModuleCat.extendScalars`
or `ModuleCat.restrictScalars`.

The mixed-integer rounding and divergence estimates use
[`Finset.negativeIndices f`](../ReasLib/Data/Finset/NegativeIndices.lean).
The index type can be any finite type with a `Fintype` instance. The values
need a linear order and a zero. Use `Finset.mem_negativeIndices_iff` to turn
membership into `f i < 0`.

**Check the upper index when migrating partial sums.** In the step-size,
weight and Hardy estimates, [`Finset.sumThrough a n`](../ReasLib/Data/Finset/SumThrough.lean)
includes `a n`. It is defined for any additive commutative monoid.
In the renewal process, [`partialSum X n ω`](../ReasLib/Probability/Process/PartialSum.lean)
sums exactly the first `n` increments. It is zero at `n = 0`.

The Moran and Wright–Fisher models use
[`ProbabilityTheory.alleleFrequency N i`](../ReasLib/Probability/Process/AlleleFrequency.lean).
The upper bound is real-valued. Use `Real.toNNReal_le_one.2` to recover the
bound in the nonnegative reals. The scale
[`Real.invSucc n`](../ReasLib/Data/Real/InvSucc.lean) is `1 / ((n : ℝ) + 1)`.
In a limit proof, give `tendsto_one_div_add_atTop_nhds_zero_nat` the type
`Tendsto Real.invSucc atTop (𝓝 0)` before applying other limit rules.

Periodic functions and functions vanishing at infinity use
[`OAI.VelocityDetection.wordPartial`](../ReasLib/Analysis/FluidMechanics/NavierStokes/VelocityDetection/JetCoordinates.lean)
for the same repeated derivative. The former comparison
`PeriodicSpace.Jets.wordPartial_tailWordPartial` reduces to `rfl`.
The proofs of smoothness also apply to both spaces.

For the ADMM case four interpolation weights, import the
[shared lookup table](../ReasLib/Optimization/Algorithms/ADMM/FiniteMemory/RationalCaseFourWeightLookups.lean).
The pilot and the lower certificate previously supplied 162 rules each.
Both now use a single set of 162 rules. Keep the final component of a rule
name, such as `lookup_literalMuF_0_0`, under
`ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.InterpolationWeights`.
The finite-index normalization rules have a separate table described below.

### Credits for retired modules

The [import table](ImportMoves.tsv) records the source repositories of
retired ReasLib modules. The following 12 modules now resolve
entirely to Mathlib imports. Their original ReasLib files carry this credit.

Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under the Apache 2.0 license. Zichen Wang and Zaiwen Wen authored
these files for [ReasLib](https://github.com/optpku/ReasLib).

* `ReasLib.Algebra.Homology.DerivedCategory.Triangulated`
* `ReasLib.Algebra.Homology.HomotopyCategory.Triangulated`
* `ReasLib.Algebra.Module.Injective.Product`
* `ReasLib.AlgebraicGeometry.Scheme.Discrete`
* `ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Composition`
* `ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyUnramified.BaseChange`
* `ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.FiniteNeighborhood`
* `ReasLib.RingTheory.Ideal.GoingDown`
* `ReasLib.RingTheory.KrullDimension.Artinian`
* `ReasLib.RingTheory.Localization.CoprimeToSix`
* `ReasLib.RingTheory.Spectrum.Prime.Chevalley`
* `ReasLib.RingTheory.Spectrum.Prime.Integral`

### Restriction of scalars on chain DGAs

Replace either of these imports

```lean
import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Composition
import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Congr
```

with the module that defines `restrictScalarsPiece` and `restrictScalarsComplex`.

```lean
import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars
```

Each retired file contained one unused private copy of
`hom_ext_of_toChainMap`. Neither file defined a public result about
composition or congruence. The ledger marks both entries as `private`.
The five older routes that used these paths now point directly to
[RestrictScalars](../ReasLib/Algebra/Homology/DifferentialGradedAlgebra/RestrictScalars.lean).

### Smaller imports

The five original modules below still expose their previous results. For a
narrower import, append one of the listed suffixes to the original module
name. For example, `import ReasLib.AlgebraicTopology.VanKampen.Refinement`
loads the refinement lemmas without the final colimit construction.

| Original module | New suffixes | Results proved in the original file |
| --- | --- | --- |
| [VanKampen](../ReasLib/AlgebraicTopology/VanKampen.lean) | `SubdivisionMorphism`, `Refinement`, `CutpointDecomposition`, `SubdivisionIndependence`, `Concatenation` | The universal property of the fundamental groupoid of an open cover |
| [ModelCell](../ReasLib/Geometry/DifferentialGeometry/Topology/Morse/Attachment/ModelCell.lean) | `NormalForm`, `AttachedRegion` | Smoothness of the rounding map |
| [ManifoldHandle](../ReasLib/Geometry/DifferentialGeometry/Topology/Morse/Attachment/ManifoldHandle.lean) | `Embedding`, `Gluing`, `Collar`, `ModifiedFunction`, `Rounding`, `Isotopy` | Estimates for the sublevel isotopy |
| [MiddleWhitney](../ReasLib/Geometry/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean) | `EuclideanModel`, `LevelGeometry`, `BoundaryArcs`, `EmbeddedDisc` | Existence of a Whitney chart and removal of an intersection pair |
| [Degrees272To287](../ReasLib/Optimization/Algorithms/ADMM/UnitCircle/LowerCertificate/CoefficientCache/Degrees272To287.lean) | `Even`, `Odd` | Representation theorems for the 16 Chebyshev coefficient rows |

### Replacing deprecated names

For coordinate vectors on a finite index type, use
`standardSimplex 𝕜 ι` from [StandardSimplex](../ReasLib/Analysis/Convex/StandardSimplex.lean).
The theorem `standardSimplex_eq_range_weights` identifies this set with
the range of the weights of `Convexity.StdSimplex 𝕜 ι`. Existing theorem
names containing `stdSimplex` continue to work.

| Retired expression or declaration | Replacement |
| --- | --- |
| `AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars.Pair f g T` | `RestrictScalars.Pair f g (ofOver T)` in the same context, as in [Pair.spec](../ReasLib/AlgebraicGeometry/AlgebraicSpace/RestrictionOfScalars.lean) |
| `RingHom.SquareZeroExtension.structureMap` | `algebraMap A B` |
| `continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate` | `continuousOn_toReal_effective_domain` |
| `continuousOn_toReal_effective_domain_of_lowerSemicontinuous_convex_univariate_of_proper` | `continuousOn_toReal_effective_domain_of_proper` |
| `conjugate_negative_sqrt_alpha_sq_sub_norm_sq_extension_eq_alpha_mul_sqrt_one_add_dualNorm_sq` | `negative_sqrt_alpha_sq_sub_norm_sq_extension_conjugate_eq` |
| `subdifferential_pointwise_max_eq_convexHull_iUnion_active_subdifferential` | `subdifferential.iSup_eq_convexHull_active` |
| `trace_orthogonal_diagonal_mul_eq_dotProduct_symmetric_eigenvalue_function` | `trace_diagonal_mul_eq_dotProduct` |
| `scalar_curvature_lower_bound_of_scalarEvolution_inFrame` | `scalar_curvature_lower_bound_of_scalarEvolution` |
| `scalar_curvature_lower_bound_of_scalarEvolution_inFrame_closedOpen` | `scalar_curvature_lower_bound_of_scalarEvolution_closedOpen` |

The last two entries are in `DifferentialGeometry.PDE.RicciFlow`.
For a global frame, supply the scalar trace, Laplacian trace and squared
Ricci norm to the [scalar curvature bounds](../ReasLib/Geometry/DifferentialGeometry/Geometry/Flow/RicciFlow/Preservation/ScalarLowerBound.lean).
Obtain the trace inequality from
`RicciTraceNormCauchySchwarzInFrame.of_metric_inverse_frame`.

This revision also removes 177 deprecated named-argument aliases across
130 declarations. Each affected parameter already has a leading underscore.
For example, in [`MeasureTheory.MeasurePreserving.map_withDensity_equiv`](../ReasLib/MeasureTheory/Measure/WithDensity.lean)
replace `(hg := proof)` with `(_hg := proof)`. Positional arguments are unchanged.

### ADMM simplification rules

The three finite-memory certificate tables share 81 simplification rules in
[FinNormalization](../ReasLib/Optimization/Algorithms/ADMM/FiniteMemory/FinNormalization.lean).
The three tables used to expose 243 names. The 162 aliases in the two
lower certificate tables have been retired. Use the 81 registered names
under `ADMM.FiniteMemory.Reconstruction.Pilot` for `rw`, `simp only`
and `dsimp only`. For example, replace
`ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Descent.finSucc4_2`
with `ADMM.FiniteMemory.Reconstruction.Pilot.lookupFinSucc4_2`.
To exclude that rule, use `simp [-ADMM.FiniteMemory.Reconstruction.Pilot.lookupFinSucc4_2]`.

## Find the source

From the repository root, use [the lookup script](../scripts/resolve_import.py)
with a dotted module name or a Lean source path. It reads the local tables
and needs Python 3.9 or newer. The default output can be pasted into a
Lean file. Use `--public` when replacing a public import.

```sh
python3 scripts/resolve_import.py ReasLib.Algebra.Algebra.Pi
python3 scripts/resolve_import.py --paths ReasLib/Algebra/Algebra/Pi.lean
python3 scripts/resolve_import.py --origins ReasLib.Probability.Martingale.ContinuousOptionalStopping
```

The first command gives `import Mathlib.Algebra.Algebra.Pi`. The second
prints the corresponding file in the pinned mathlib checkout. It defines
[`Pi.algebraMap_def` and `Pi.algebraMap_apply`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Algebra/Pi.lean#L43-L48).

Here the base ring is fixed. The related
[product-ring identity in StacksFrontier](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/RingTheory/IntegralClosure/Pi.lean#L53-L57)
allows a different base ring in each coordinate.

Some old module comments described a mathematical goal. For instance,
`ReasLib.AlgebraicGeometry.Scheme.Blowup.CommonRefinement` had no
declaration. The finite-family result for admissible blowups is
[`Stacks.Blowup.exists_admissibleBlowup_dominating`](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleDominating.lean#L437).
It belongs to StacksFrontier, outside the
[StacksCore integration](../ATTRIBUTION.md#stacks-project-and-stackscore).
The dependencies listed for the old file do not supply that result.

The `comment_tags` column records explicit `@stack` references from
1,351 retired files. It lists 1,205 distinct tags. A dash means that
the file had no such reference. For example, the former determinant
perturbation file cited [Tag 0FJK](https://stacks.math.columbia.edu/tag/0FJK)
and declared a local notation. The related
[`determinantEquiv_eq_of_homotopic_surjections`](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/Homology/TwoTermComplex/DeterminantLine/Homotopy.lean#L648-L652)
is in StacksFrontier. Use the first command below to read the citations
and the second to find declarations registered by the StacksCore integration.

```sh
python3 scripts/resolve_import.py --references ReasLib.Algebra.Homology.CochainComplex.Determinant.Perturbation
python3 scripts/resolve_import.py --tag 000C
```

The former `ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtension`
file also declared a local notation. The proof of
[`DeGiorgi.exists_unitBall_W1p_extension`](../ReasLib/Geometry/DifferentialGeometry/External/DeGiorgi/BallExtensionEstimates.lean#L165)
is in `BallExtensionEstimates`. Import that module to use the theorem.

The former `ReasLib.Algebra.Homology.SpectralSequence.Grothendieck`
entry grouped related modules, including the
[spectral sequence definitions](../ReasLib/Algebra/Homology/SpectralSequence/Grothendieck/Basic.lean).
The upstream
[existence theorem for a composite of right derived functors](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/Algebra/Homology/SpectralSequence/Grothendieck.lean#L72-L153)
also belongs to StacksFrontier. The local entry contained no proof of it.

For the original 16,891 paths in the import ledger, the
[declaration history](DeclarationOrigins.tsv) tracks 157 named declarations,
including 121 theorems and lemmas, found in earlier snapshots of seven
paths. Use `--origins` for names, locations and the kind of change.
Earlier records include a line number. For this round the command gives
the current file, and `--declaration` also gives argument notes. Each historical row identifies
its source revision. Some helpers were generalized, renamed or replaced by
a local instance. Private names and old signatures may be unavailable to
clients. The remaining paths had no recorded declaration in the checked
history, which begins at `541b52ac5` for the oldest files.

After changing imports, check any `open` or `open scoped` commands.
A former module could register an otherwise empty namespace. Remove only
arguments that no longer resolve and build the affected file.

## Sources reorganized by subject

The [RH import table](RiemannHypothesis/Imports.tsv) maps 214 former paths
to 213 current modules. The former `Main` and `Nonvanishing` modules share
[one L-series file](../ReasLib/NumberTheory/LSeries/RiemannHypothesis.lean).

The [StacksCore table](StacksCore.tsv) lists the destinations of all 445
source files at the [pinned revision](../ATTRIBUTION.md#stacks-project-and-stackscore).
Use `--paths` with the original StacksCore path. It prints one file per
line, including mathlib files where appropriate. For four sources, some
tags are registered in additional modules. The tool prints those locations
separately on standard error. Adapted results may have new names or types.

```sh
python3 scripts/resolve_import.py --paths ReasLib.NumberTheory.RiemannHypothesis.Main
python3 scripts/resolve_import.py --paths StacksCore/CategoryTheory/Filtration/Strict.lean
```

### Shared constructions in the StacksCore integration

**Using an imported construction in an existing proof.** The
[single-step filtration](../ReasLib/CategoryTheory/Filtration/Single.lean)
from StacksCore works on an object `W` of any category with a zero object.
Its `p`-th subobject is `⊤` when `p ≤ n` and `⊥` otherwise. The
[stupid filtration of a cochain complex](../ReasLib/Algebra/Homology/CochainComplex/Filtration/Stupid.lean)
now takes `FilteredObject.single n (K.X n)` in degree `n`. This replaces
the separate definition of the subobjects and their monotonicity proof.
Termwise finiteness follows from `fun n => Filtration.isFinite_single n (K.X n)`.
The compatibility proof for the differential uses the shape of the complex.

**Generalizing a result.** The original matrix equivalence relation used
ring algebras over a field. [The shared definition](../ReasLib/Algebra/CentralSimple/BrauerGroup/Group.lean)
works for semiring algebras over a commutative semiring.
`Algebra.MatrixEquivalent.tensorProduct` proves compatibility with tensor
products. Brauer group multiplication uses this theorem for finite-dimensional
central simple algebras over a field. The same theorem also applies over `ℕ`.

```lean
import ReasLib.Algebra.CentralSimple.BrauerGroup.Group
open scoped TensorProduct

example : Algebra.MatrixEquivalent ℕ (ℕ ⊗[ℕ] ℕ) (ℕ ⊗[ℕ] ℕ) := by
  have h : Algebra.MatrixEquivalent ℕ ℕ ℕ :=
    ⟨1, 1, one_ne_zero, one_ne_zero, ⟨AlgEquiv.refl⟩⟩
  exact h.tensorProduct h
```

**Reusing an existing ReasLib structure.** For
[relative inertia](../ReasLib/CategoryTheory/Inertia/Relative.lean),
the library keeps the category induced from `Inertia S`. The morphism
constructor `RelativeInertia.homMk F (X := X) (Y := Y) f h` packages an
underlying arrow and its intertwining equation. Applying `RelativeInertia.hom`
recovers `f` by definitional equality.

For [categories fibered in groupoids](../ReasLib/CategoryTheory/Fibered/InGroupoids/Fibers.lean),
the class `Functor.IsFibered.InGroupoids` already existed. The integration
added `iff_lifts` and `iff_isFibered_fibersGroupoid` so that proofs can use
the lifting condition or the characterization by fibers with the same class.

### Find a declaration by Stacks tag

The [tag index](StacksTags.tsv) covers 1,157 mappings for 508 distinct tags
in the pinned StacksCore sources. A tag can refer to several declarations.
Use the following command to print one line for each distinct declaration
and registration file. The columns give the source path with a one-based
line number, the current Lean name and the file that registers the tag.

```sh
python3 scripts/resolve_import.py --tag 000C
```

For tag `000C`, the proof of `ZFSet.exists_mem_vonNeumann` is in
[mathlib](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/SetTheory/ZFC/VonNeumann.lean#L84-L85).
[SetTheory/References.lean](../ReasLib/SetTheory/References.lean#L19)
registers this result with `add_to_stacks`. Removing that command would lose
the reference. The registration and declaration files differ in 700 mappings.

The table retains each source name and module even when several rows
identify the same current declaration. It covers the StacksCore integration.
Other Stacks tags may be available in mathlib. For references to Lean itself,
the script looks for the source under `LEAN_SYSROOT` or the pinned Elan
toolchain. If unavailable, the printed path starts with `$(lean --print-prefix)`.

## Earlier migrations

The [original consolidation table](ModuleConsolidation.tsv) records 508 older
paths, each with one direct consumer at that stage. First look up the second
column. If that destination is also retired, follow it through the import
ledger. The [two-step routes](ConsolidationRoutes.tsv) cover all 487 such
rows, which are shells or indexes. The remaining 21 destinations in the
table's rows are still directly importable.

For example, replace `import ReasLib.Analysis.Polynomial.RootRotation` with
`import ReasLib.Analysis.Polynomial.Sendov`. The lemma
`Polynomial.roots_scaleVariable_norm_le` keeps its name.

The 228 destinations absorb 243 index modules, 251 shells with no declarations,
and 14 source files containing 22 named declarations. The last column records
the space-separated names moved from each source file. A dash indicates an
index or shell. Compiler-generated internal names are excluded.
For all 22 moved declarations, `--origins` prints the new file and line.
For example, the lemma above moved from line 26 of `RootRotation.lean`
to [line 43 of Sendov.lean](../ReasLib/Analysis/Polynomial/Sendov.lean#L43).

```sh
python3 scripts/resolve_import.py --origins ReasLib.Analysis.Polynomial.RootRotation
```

The [additional retirement list](Retired435.txt) records 586 more module
paths. All are present in revision `497cc8961`. The check requires them to
be unique and absent from the root import graph and the other two lists.
The three former
compatibility imports under `NumberTheory.PrimeNumberTheoremAnd.Unused`
are covered by the import ledger and the [analysis module list](../ATTRIBUTION.md#primenumbertheoremand).

### Finding an earlier geometry result

For 64 of those earlier paths, the [declaration history](DeclarationOrigins.tsv)
also lists 187 public results. This is a partial index. Each `same-type` row
matches a compiled DifferentialGeometry theorem to a current theorem after
aligning universe parameters and ignoring binder names. The proofs may differ.
The `corollary` row points to the result used in the
[checked derivation](../scripts/CheckModuleConsolidation.lean).

For example, the four public results formerly in `SymmetricCutoff` now use
[`Real.smoothTransition.one_sub` and `strictMonoOn`](../ReasLib/Analysis/SpecialFunctions/SmoothTransitionBounds.lean)
and [`Real.smoothTransition.integral_zero_one`](../ReasLib/Analysis/SpecialFunctions/SmoothTransition/Interval.lean).
The [standard cap profile](../ReasLib/Geometry/DifferentialGeometry/Geometry/Metric/StandardCap/Profile.lean)
uses the last result directly. Use the following commands to compare current
locations with the full historical source in a clone containing the revision.

```sh
python3 scripts/resolve_import.py --origins ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Cutoff.SymmetricCutoff
git show 497cc8961:ReasLib/Geometry/DifferentialGeometry/Analysis/Calculus/Cutoff/SymmetricCutoff.lean
```

For any of the 586 paths, the lookup script prints a `git show` command when
no direct import replacement is known. A result may have a different name or
follow from a more general statement in another subject.

After building the library, run
`lake env lean --tstack=400000 scripts/CheckModuleConsolidation.lean`.
It checks that retired paths are absent, all replacement modules are loaded,
the two-step routes agree with the ledger, and each moved declaration still
belongs to its recorded destination.
