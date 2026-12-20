/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact
import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square
import ReasLib.CategoryTheory.Homology.SpectralSequence.FiniteAbutment
import ReasLib.CategoryTheory.Sites.AbelianSheaf.Exactness
import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Comparison
import ReasLib.CategoryTheory.Sites.ConstantSheaf.Restriction
import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
import ReasLib.CategoryTheory.Sites.Simplicial.SliceAugmentation
import ReasLib.NumberTheory.Padics.PrimeTo.ArithmeticBoundary
import ReasLib.NumberTheory.Padics.PrimeTo.SourceArithmetic
import ReasLib.RingTheory.Topology.AdicStar
import ReasLib.Topology.Algebra.Category.ProfiniteGrp.ContinuousTrace
import ReasLib.Topology.Algebra.CoveringGroup
import ReasLib.Topology.Algebra.CoveringHom
import ReasLib.Topology.Algebra.Group.FiniteGeneration
import ReasLib.Topology.Algebra.Group.OrbitMap
import ReasLib.Topology.Algebra.Group.SequentialColimitCounterexample
import ReasLib.Topology.Algebra.InfiniteSum.Comparison
import ReasLib.Topology.Algebra.InfiniteSum.Cutoff
import ReasLib.Topology.Algebra.InfiniteSum.Multiplicity
import ReasLib.Topology.Algebra.InfiniteSum.Reciprocal
import ReasLib.Topology.Algebra.LinearTopology.Completion.Ring
import ReasLib.Topology.Algebra.Module.Adic
import ReasLib.Topology.Algebra.Module.AffineMap
import ReasLib.Topology.Algebra.Module.AffineSubspace
import ReasLib.Topology.Algebra.Module.FiniteDimension
import ReasLib.Topology.Algebra.Module.Kernel
import ReasLib.Topology.Algebra.Module.PowerSeriesDirectSum
import ReasLib.Topology.Algebra.Module.WeakSpace
import ReasLib.Topology.Algebra.OpenSubgroup
import ReasLib.Topology.Algebra.Ring.Taut
import ReasLib.Topology.Algebra.Support
import ReasLib.Topology.Algebra.TensorProduct.CompletedRing.ModuleComparison
import ReasLib.Topology.Algebra.TensorProduct.CountablyIndexed
import ReasLib.Topology.Algebra.Translation
import ReasLib.Topology.Artinian
import ReasLib.Topology.Baire
import ReasLib.Topology.Bases.OpenCover
import ReasLib.Topology.Bases.Refinement
import ReasLib.Topology.BoundedFunction
import ReasLib.Topology.Category.GrpTopCat.Limits
import ReasLib.Topology.Category.LCCat.ProperHypercovering
import ReasLib.Topology.Category.LCCat.Simplicial
import ReasLib.Topology.Category.LCCat.SmallStage
import ReasLib.Topology.Category.LCCat.SmallToSlice.Cohomology
import ReasLib.Topology.Category.ProfiniteGrp.Completion
import ReasLib.Topology.Category.ProfiniteGrp.InertiaDiagram
import ReasLib.Topology.Category.ProfiniteGrp.PrimeToP
import ReasLib.Topology.Category.ProfiniteGrp.Recognition
import ReasLib.Topology.Category.Stonean.Minimal
import ReasLib.Topology.Category.TopCat.DiagramOpens.Cohomology
import ReasLib.Topology.Category.TopCat.GenericPoint
import ReasLib.Topology.Category.TopCat.Limits.Cofiltered
import ReasLib.Topology.Category.TopCat.Limits.Noncompact
import ReasLib.Topology.Category.TopCat.Subset.Cocontinuity
import ReasLib.Topology.Category.TopCat.Wedge
import ReasLib.Topology.Catenary.TwistedFlags
import ReasLib.Topology.Circle.AngleDifference
import ReasLib.Topology.Circle.AngleLift
import ReasLib.Topology.Circle.DiskFixedPoint
import ReasLib.Topology.Circle.DiskRetraction
import ReasLib.Topology.Circle.FixedPoint
import ReasLib.Topology.Circle.NoRetraction
import ReasLib.Topology.Circle.PolynomialBoundary
import ReasLib.Topology.Circle.VanishingStep
import ReasLib.Topology.Cocountable
import ReasLib.Topology.Cofinite.GenericStalk
import ReasLib.Topology.Cofinite.Pointed
import ReasLib.Topology.Compact.Basic
import ReasLib.Topology.Compact.NetCriteria
import ReasLib.Topology.Compact.RealValued
import ReasLib.Topology.Compact.UniqueCluster
import ReasLib.Topology.CompactOpen.Neighborhood
import ReasLib.Topology.CompactOpen.Refinement
import ReasLib.Topology.Compactification.EuclideanSphere
import ReasLib.Topology.Compactification.OnePoint
import ReasLib.Topology.Compactness.Basic
import ReasLib.Topology.Compactness.Closed
import ReasLib.Topology.Compactness.ClosedPoints
import ReasLib.Topology.Compactness.Hausdorff
import ReasLib.Topology.Compactness.Image
import ReasLib.Topology.Compactness.OpenMap
import ReasLib.Topology.Compactness.Positivity
import ReasLib.Topology.Compactness.References
import ReasLib.Topology.Compactness.UniformPositivity
import ReasLib.Topology.Connected.Components
import ReasLib.Topology.Connected.Order
import ReasLib.Topology.Connected.Punctured
import ReasLib.Topology.Connected.References
import ReasLib.Topology.ConnectedComponents.ClopenCounterexample
import ReasLib.Topology.ConnectedComponents.Finite
import ReasLib.Topology.ConnectedComponents.Maps
import ReasLib.Topology.ConnectedComponents.Pullback
import ReasLib.Topology.Constructible.Preimage
import ReasLib.Topology.Continuity
import ReasLib.Topology.Continuity.LocalSheet
import ReasLib.Topology.ContinuousMap.ArzelaAscoli
import ReasLib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import ReasLib.Topology.ContinuousMap.Bounded.Separability
import ReasLib.Topology.ContinuousMap.Bounded.Separation
import ReasLib.Topology.ContinuousMap.Bounded.StoneWeierstrass
import ReasLib.Topology.ContinuousMap.CompactlySupported.Interval
import ReasLib.Topology.ContinuousMap.SmallLipschitzGraph.FixedPoint
import ReasLib.Topology.CoordinateBox
import ReasLib.Topology.Counterexamples.DiscreteTwoPoint.Sheaf
import ReasLib.Topology.Counterexamples.NotWLocal
import ReasLib.Topology.Counterexamples.TwoClosedPoints.Sheaf
import ReasLib.Topology.Cover.OpenClosed
import ReasLib.Topology.Covering.Basic
import ReasLib.Topology.Covering.BranchingInterval
import ReasLib.Topology.Covering.Classification
import ReasLib.Topology.Covering.Limit
import ReasLib.Topology.Covering.Product
import ReasLib.Topology.Covering.Pullback
import ReasLib.Topology.DenseRange.Pointwise
import ReasLib.Topology.Discrete.Permutation
import ReasLib.Topology.EMetricSpace.ArcLength
import ReasLib.Topology.EMetricSpace.BoundedVariation
import ReasLib.Topology.EMetricSpace.FiniteDistance
import ReasLib.Topology.EMetricSpace.LocalLipschitz
import ReasLib.Topology.EMetricSpace.Nonexpansive
import ReasLib.Topology.EMetricSpace.PeriodicVariation
import ReasLib.Topology.ExtremallyDisconnected.References
import ReasLib.Topology.Filter.Composition
import ReasLib.Topology.Filter.NetConvergence
import ReasLib.Topology.Filter.UncurrySlice
import ReasLib.Topology.FixedPoint.Kakutani
import ReasLib.Topology.Hamming
import ReasLib.Topology.Homotopy.Algebra
import ReasLib.Topology.Homotopy.FiniteCover
import ReasLib.Topology.Homotopy.Lifting
import ReasLib.Topology.Homotopy.NonAntipodal
import ReasLib.Topology.Homotopy.Relative
import ReasLib.Topology.Indicator
import ReasLib.Topology.Instances.EReal.Basis
import ReasLib.Topology.Instances.EReal.Function
import ReasLib.Topology.Instances.EReal.Uniformity
import ReasLib.Topology.Instances.Matrix
import ReasLib.Topology.InteriorAvoidance
import ReasLib.Topology.IrreducibleComponents
import ReasLib.Topology.IrreducibleComponents.AtPoint
import ReasLib.Topology.IrreducibleComponents.FiniteCover
import ReasLib.Topology.Jacobson.Basic
import ReasLib.Topology.Jacobson.Constructible
import ReasLib.Topology.Jacobson.LocallyClosed
import ReasLib.Topology.Jacobson.Surjective
import ReasLib.Topology.KrullDimension.Equidimensional
import ReasLib.Topology.KrullDimension.FiniteChain
import ReasLib.Topology.KrullDimension.Hausdorff
import ReasLib.Topology.KrullDimension.ProperIntersection
import ReasLib.Topology.KrullDimension.PureCodimension
import ReasLib.Topology.KrullDimension.Stratum
import ReasLib.Topology.KrullDimension.TailInterval
import ReasLib.Topology.LocallyClosed.Subsets
import ReasLib.Topology.LocallyClosed.Union.Finite
import ReasLib.Topology.LocallyConstant.Algebra
import ReasLib.Topology.LocallyConstant.Clopen
import ReasLib.Topology.LocallyFinite.Intervals
import ReasLib.Topology.Maps.ClosedQuotient
import ReasLib.Topology.Maps.LocallyClosed
import ReasLib.Topology.Maps.Proper.Projection
import ReasLib.Topology.Maps.References
import ReasLib.Topology.Maps.WellPosed
import ReasLib.Topology.MetricContinuity
import ReasLib.Topology.MetricSpace.Antilipschitz
import ReasLib.Topology.MetricSpace.CantorIntersection
import ReasLib.Topology.MetricSpace.ClosedBallExhaustion
import ReasLib.Topology.MetricSpace.ClosedBallIntersection
import ReasLib.Topology.MetricSpace.Continuity
import ReasLib.Topology.MetricSpace.EnclosingRadius
import ReasLib.Topology.MetricSpace.Excess
import ReasLib.Topology.MetricSpace.Holder
import ReasLib.Topology.MetricSpace.InfDist
import ReasLib.Topology.MetricSpace.InfDistUnionRange
import ReasLib.Topology.MetricSpace.Interior
import ReasLib.Topology.MetricSpace.Isolation
import ReasLib.Topology.MetricSpace.IsometricSMul
import ReasLib.Topology.MetricSpace.LocalMinOn
import ReasLib.Topology.MetricSpace.OpenBallUnion
import ReasLib.Topology.MetricSpace.OrbitGeneration
import ReasLib.Topology.MetricSpace.PairwiseSeparation
import ReasLib.Topology.MetricSpace.Projection
import ReasLib.Topology.MetricSpace.RadialApproximation
import ReasLib.Topology.MetricSpace.RealBouquet
import ReasLib.Topology.MetricSpace.ShrinkingBalls
import ReasLib.Topology.MetricSpace.Sphere
import ReasLib.Topology.MetricSpace.SupportDistance
import ReasLib.Topology.MetricSpace.TotallyBounded
import ReasLib.Topology.NNReal
import ReasLib.Topology.Neighborhood
import ReasLib.Topology.Noetherian.Basic
import ReasLib.Topology.NonSpectralCounterexample
import ReasLib.Topology.NowhereDense.Preimage
import ReasLib.Topology.NowhereDense.Subspace
import ReasLib.Topology.OpenCover.Basic
import ReasLib.Topology.OpenCover.DisjointClopen
import ReasLib.Topology.OpenCover.LocallyFinite
import ReasLib.Topology.OpenCover.Pair
import ReasLib.Topology.OpenCover.PathConnected
import ReasLib.Topology.Order.ConditionalSupremum
import ReasLib.Topology.Order.Connected
import ReasLib.Topology.Order.Counterexamples
import ReasLib.Topology.Order.Epigraph
import ReasLib.Topology.Order.HellySelection
import ReasLib.Topology.Order.LimitAtInfinity
import ReasLib.Topology.Order.Monotone
import ReasLib.Topology.Order.MonotoneConvergence
import ReasLib.Topology.Order.PartialMax
import ReasLib.Topology.Order.StrictLocalMin
import ReasLib.Topology.PathSubdivision
import ReasLib.Topology.Periodic
import ReasLib.Topology.Pi
import ReasLib.Topology.Polynomial
import ReasLib.Topology.Presheaf.Cech.Ordered
import ReasLib.Topology.Presheaf.Cech.Total
import ReasLib.Topology.Presheaf.Localization
import ReasLib.Topology.ProdSlice
import ReasLib.Topology.ProjectiveSpace.Universal
import ReasLib.Topology.RationalTime
import ReasLib.Topology.Real.IntegerAvoidance
import ReasLib.Topology.References
import ReasLib.Topology.SchwartzBruhat.LocalDefs
import ReasLib.Topology.Semicontinuity.BallEnvelope.ClosedBall
import ReasLib.Topology.Semicontinuity.BallEnvelope.FixedPoint
import ReasLib.Topology.Semicontinuity.CompactInfimum
import ReasLib.Topology.Semicontinuity.CompactMinimizers
import ReasLib.Topology.Semicontinuity.EReal
import ReasLib.Topology.Semicontinuity.EnvelopeEpigraph
import ReasLib.Topology.Semicontinuity.Finite
import ReasLib.Topology.Semicontinuity.Neighborhood
import ReasLib.Topology.Semicontinuity.Net
import ReasLib.Topology.Semicontinuity.Sequential
import ReasLib.Topology.Semicontinuity.WithTop
import ReasLib.Topology.SeparateContinuity
import ReasLib.Topology.Separation.OpenSeparation
import ReasLib.Topology.Sequences.Cofinal
import ReasLib.Topology.Sequences.Interleave
import ReasLib.Topology.Sequences.NatCast
import ReasLib.Topology.Sheaf.Cohomology.Cech
import ReasLib.Topology.Sheaf.Cohomology.Cech.Connecting
import ReasLib.Topology.Sheaf.Cohomology.ClosedUnion
import ReasLib.Topology.Sheaf.Cohomology.CompactOpen.Difference
import ReasLib.Topology.Sheaf.Cohomology.SpecializingPreimage
import ReasLib.Topology.Sheaf.CompactOpen.Intersection
import ReasLib.Topology.Sheaf.Derived.Basic
import ReasLib.Topology.Sheaf.ExtensionByInitial.Presentation
import ReasLib.Topology.Sheaf.Indiscrete
import ReasLib.Topology.Sheaf.OpenClosed
import ReasLib.Topology.Sheaf.OpenSubset
import ReasLib.Topology.Sheaf.Space
import ReasLib.Topology.Sheaf.Support.ClosedSubset.GlobalSections
import ReasLib.Topology.Sheaf.Support.ClosedSubset.Pointed.Kernel
import ReasLib.Topology.Sheaf.Types.Empty
import ReasLib.Topology.Sheaves.Abelian.CountableProducts
import ReasLib.Topology.Sheaves.Abelian.Over
import ReasLib.Topology.Sheaves.Algebraic.DeRham.DirectImage
import ReasLib.Topology.Sheaves.Algebraic.DeRham.InverseImage
import ReasLib.Topology.Sheaves.Algebraic.FreeAlgebra.Stalk
import ReasLib.Topology.Sheaves.Basis.Algebraic.Basic
import ReasLib.Topology.Sheaves.Basis.Algebraic.SectionFamilies
import ReasLib.Topology.Sheaves.Basis.Cofinal
import ReasLib.Topology.Sheaves.Basis.Comparison
import ReasLib.Topology.Sheaves.Basis.Extension
import ReasLib.Topology.Sheaves.Basis.Stalks
import ReasLib.Topology.Sheaves.CommRing.Pullback
import ReasLib.Topology.Sheaves.CommRing.Pushforward
import ReasLib.Topology.Sheaves.ContinuousFunctions.Algebra
import ReasLib.Topology.Sheaves.Coproduct
import ReasLib.Topology.Sheaves.Glue
import ReasLib.Topology.Sheaves.LocallyConstant
import ReasLib.Topology.Sheaves.OpenCover.Morphisms
import ReasLib.Topology.Sheaves.Pointwise.BasisSubgroups
import ReasLib.Topology.Sheaves.Pointwise.DirectSum
import ReasLib.Topology.Sheaves.Pointwise.Product.AddCommGrp
import ReasLib.Topology.Sheaves.Pointwise.SectionwiseDiscrete
import ReasLib.Topology.Sheaves.Pullback.Adjunction
import ReasLib.Topology.Sheaves.Pullback.IdentityOnOpens
import ReasLib.Topology.Sheaves.Ring.FirstOrderThickening.RelativeDiagram
import ReasLib.Topology.Sheaves.Ring.Pullback
import ReasLib.Topology.Sheaves.Simplicial.Cartesian
import ReasLib.Topology.Sheaves.Simplicial.StageCohomology
import ReasLib.Topology.Sheaves.Simplicial.System
import ReasLib.Topology.Sheaves.Types.Constant
import ReasLib.Topology.Sheaves.Types.FilterGerm
import ReasLib.Topology.Sheaves.Types.Sheafification
import ReasLib.Topology.Shrinking.PrescribedIntersections
import ReasLib.Topology.Shrinking.RelativeTuplewise
import ReasLib.Topology.Shrinking.RelativelyCompact
import ReasLib.Topology.Shrinking.Tuplewise
import ReasLib.Topology.Sierpinski
import ReasLib.Topology.Sober.Indiscrete
import ReasLib.Topology.Sober.IrreducibleComponent
import ReasLib.Topology.Sober.Kolmogorov
import ReasLib.Topology.Sober.Subsingleton
import ReasLib.Topology.Specialization.FivePoint
import ReasLib.Topology.Sphere.Connected
import ReasLib.Topology.Stratification.Good
import ReasLib.Topology.Stratification.Initial
import ReasLib.Topology.UniformSpace.Ascoli
import ReasLib.Topology.UniformSpace.Cauchy
import ReasLib.Topology.UniformSpace.HeineCantor
import ReasLib.Topology.UpperStepTime

/-!
# Topology infrastructure library

Top-level entry point for the topology infrastructure used by the Stacks Project formalization.
This library extends Mathlib's topology/sheaves API with constructions needed for algebraic
geometry.

## Organization

- `Opens`: pure topology of open subsets (inclusions, subspace representation, section comparison)
- `Presheaf`: presheaf-level constructions (extension by initial, filtered stalks)
- `Sheaf`: sheaf-level constructions (basis sheaves, gluing, subset pushforward, flasque, etc.)
- `OpenCover`: topological open covers
- `Counterexamples`: reusable topological and sheaf-theoretic counterexamples
- `Shrinking`: compact-subset and tuplewise shrinking of open families
- `Compactness`: compact Hausdorff, closed-point, and Alexander-subbase extensions
- `ConnectedComponents`: clopen descriptions and map/fiber APIs for connected components
- `Category`: categorical API for `TopCat`, profinite and Stonean spaces, topological groups,
  and topological commutative rings
- `ClosedPoints`: specialization criteria and homeomorphism transport for closed points
- `Maps`: equality loci, spectral ranges, and open/closed quotient-map transport
- `LocallyClosed` and `Constructible`: finite decompositions and irreducible-trace criteria
- `ConstructibleTopology`, `Jacobson`, and `NowhereDense`: patch topology, closed-point traces,
  and local nowhere-dense API
- `IrreducibleCloseds` and `Sober`: soberification and Kolmogorov reflection
- `Noetherian`, `Catenary`, `KrullDimension`, `Specialization`: dimension infrastructure
- `CompactOpen` and `Spectral`: compact-open diagrams and spectral-space applications
- `Stratification`, `ExtremallyDisconnected`, `Cofinite`, `Sierpinski`, and `Sum`: reusable
  decomposition, compactification, and counterexample infrastructure

## Import guide

- For open-subset infrastructure: `import ReasLib.Topology.Opens`
- For all category-level topology infrastructure: `import ReasLib.Topology.Category`
- For `TopCat` only: `import ReasLib.Topology.Category.TopCat`
- For profinite-space recognition: `import ReasLib.Topology.Category.Profinite.Recognition`
- For profinite-group finite-limit presentations:
  `import ReasLib.Topology.Category.ProfiniteGrp.Recognition`
- For Stonean lifts and minimal-cover comparisons:
  `import ReasLib.Topology.Category.Stonean`
- For topological groups: `import ReasLib.Topology.Category.GrpTopCat`
- For topological commutative rings: `import ReasLib.Topology.Category.TopCommRingCat`
- For presheaf extension by initial (`jₚ!`): `import ReasLib.Topology.Presheaf.ExtensionByInitial`
- For sheaf extension by initial (`j!`): `import ReasLib.Topology.Sheaf.ExtensionByInitial`
- For coefficient-independent open-subspace restriction: `import ReasLib.Topology.Sheaf.OpenSubset`
- For basis sheaves: `import ReasLib.Topology.Sheaf.OnBasis`
- For gluing/descent: `import ReasLib.Topology.Sheaf.Gluing`
- For filter-germ maps from type-valued stalks: `import ReasLib.Topology.Sheaves.Types.FilterGerm`
- For the two-closed-points tail-sheaf counterexample:
  `import ReasLib.Topology.Counterexamples.TwoClosedPoints`
- For subset pushforward: `import ReasLib.Topology.Sheaf.Subset`
- For quotient-map subset transport: `import ReasLib.Topology.Maps.OpenQuotient`
- For retrocompact ranges of spectral maps: `import ReasLib.Topology.Maps.Spectral`
- For compact-space closed points: `import ReasLib.Topology.Compactness.ClosedPoints`
- For Alexander finite-refinement subbasis arguments: `import ReasLib.Topology.Compactness.Alexander`
- For clopen descriptions of connected components:
  `import ReasLib.Topology.ConnectedComponents.Clopen`
- For tuplewise shrinking of compact open covers: `import ReasLib.Topology.Shrinking`
- For the common tuple-controlled cover condition:
  `import ReasLib.Topology.Shrinking.Controlled`
- For prescribed finite intersections in a shrinking:
  `import ReasLib.Topology.Shrinking.PrescribedIntersections`
- For compact-open cover-refinement data:
  `import ReasLib.Topology.CompactOpen.Refinement`
- For constructible unions of locally closed subsets:
  `import ReasLib.Topology.Constructible.LocallyClosedUnion`
- For arbitrary or finite unions of locally closed subsets:
  `import ReasLib.Topology.LocallyClosed.Union.Basic` or
  `import ReasLib.Topology.LocallyClosed.Union.Finite`
- For constructible-topology and spectral-space criteria:
  `import ReasLib.Topology.ConstructibleTopology.Spectral`
- For local Noetherianity and its transport API: `import ReasLib.Topology.Noetherian.Basic`
- For closed-point traces in locally constructible subsets:
  `import ReasLib.Topology.Jacobson.LocallyConstructible`
- For closed-point trace equivalence factories:
  `import ReasLib.Topology.Jacobson.ClosedPoints` or
  `import ReasLib.Topology.Jacobson.Constructible`
- For stable-subset diagrams:
  `import ReasLib.Topology.Category.TopCat.StableSubset`
- For open and compact-open descent along a cofiltered limit:
  `import ReasLib.Topology.Category.TopCat.Limits.Cofiltered`
- For recognizing a `TopCat` limit from its underlying type cone and a preimage basis:
  `import ReasLib.Topology.Category.TopCat.Limits.Recognition`
- For compactness of an arbitrary compact Hausdorff limiting cone:
  `import ReasLib.Topology.Category.TopCat.Limits.Compact`
- For finite good stratification refinements:
  `import ReasLib.Topology.Stratification.Refinement`
- For the order structure on open normal subgroups:
  `import ReasLib.Topology.Algebra.OpenNormalSubgroup`
- For constructible stability: `import ReasLib.Topology.Constructible.Specialization`
- For dimension-function catenarity and local existence: `import ReasLib.Topology.Specialization.Dimension.Catenary`
- For soberification: `import ReasLib.Topology.Sober.Soberification`
- For compact-open intersection limits: `import ReasLib.Topology.CompactOpen.Intersection`
- For everything: `import ReasLib.Topology`
-/
