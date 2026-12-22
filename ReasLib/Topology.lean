/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Baire.CompleteMetrizable
public import ReasLib.Topology.Catenary
public import ReasLib.Topology.Bases.Refinement
public import ReasLib.Topology.Category.GrpTopCat.Concrete
public import ReasLib.Topology.Category.GrpTopCat.Limits
public import Mathlib.Topology.Category.Profinite.Basic
public import ReasLib.Topology.Category.ProfiniteGrp.Recognition
public import ReasLib.Topology.Category.Stonean.Minimal
public import ReasLib.Topology.Category.TopCat.GenericPoint
public import Mathlib.Topology.Category.TopCat.Limits.Cofiltered
public import Mathlib.Topology.Sets.Compacts
public import ReasLib.Topology.Category.TopCat.StableSubset
public import Mathlib.Topology.Category.TopCommRingCat
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.Topology.Cofinite.Pointed
public import ReasLib.Topology.Compactness.Closed
public import ReasLib.Topology.Compactness.LocallyCompact
public import ReasLib.Topology.CompactOpen.Difference
public import ReasLib.Topology.CompactOpen.Neighborhood
public import ReasLib.Topology.CompactOpen.Refinement
public import ReasLib.Topology.ConnectedComponents.Finite
public import ReasLib.Topology.ConnectedComponents.ClopenCounterexample
public import ReasLib.Topology.ConnectedComponents.Clopen
public import Mathlib.Topology.Connected.CardComponents
public import Mathlib.Topology.Spectral.Basic
public import ReasLib.Topology.Counterexamples.TwoClosedPoints.Sheaf
public import ReasLib.Topology.LocallyClosed.FiniteUnion
public import ReasLib.Topology.LocallyClosed.LocalUnion
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import ReasLib.Topology.Discrete.Permutation
public import ReasLib.Topology.IrreducibleCloseds.Hausdorff
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import ReasLib.Topology.IrreducibleComponents
public import ReasLib.Topology.Jacobson.Basic
public import ReasLib.Topology.Jacobson.Constructible
public import ReasLib.Topology.Jacobson.LocallyClosed
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.Topology.KrullDimension.FiniteChain
public import ReasLib.Topology.KrullDimension.Hausdorff
public import ReasLib.Topology.KrullDimension.Stratum
public import ReasLib.Topology.KrullDimension.TailInterval
public import ReasLib.Topology.LocallyClosed.Subsets
public import ReasLib.Topology.LocallyClosed.Union.Finite
public import ReasLib.Topology.Maps.ClosedQuotient
public import ReasLib.Topology.Maps.Proper.QuasiProper
public import ReasLib.Topology.Maps.Proper.Projection
public import ReasLib.Topology.Noetherian.Basic
public import ReasLib.Topology.Noetherian.Compactness
public import ReasLib.Topology.NowhereDense.Subspace
public import ReasLib.Topology.Opens.Instances
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Basis
public import Mathlib.Topology.Sheaves.Points
public import ReasLib.Topology.Opens.Subspace
public import Mathlib.Data.PNat.Order
public import ReasLib.Topology.Presheaf.ExtensionByInitial.Functor
public import ReasLib.Topology.Sheaves.Stalks.Filtered
public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import ReasLib.Topology.Presheaf.Cech.Comparison
public import ReasLib.Topology.Presheaf.Cech.Ordered
public import ReasLib.Topology.Presheaf.Cech.TermIso
public import Mathlib.Topology.Sheaves.Flasque
public import ReasLib.Topology.Sheaf.Subset.General
public import ReasLib.Topology.Sheaf.Support
public import ReasLib.Topology.Sheaves.Basis.Cover
public import ReasLib.Topology.Sheaves.Basis.Comparison
public import ReasLib.Topology.Sheaves.Basis.Extension
public import ReasLib.Topology.Sheaves.Basis.Cofinal
public import ReasLib.Topology.Sheaves.Basis.SectionFamilies
public import ReasLib.Topology.Sheaves.Basis.Stalks
public import ReasLib.Topology.Sheaves.OpenCover.Morphisms
public import ReasLib.Topology.OpenCover.Basic
public import ReasLib.CategoryTheory.Functor.Algebraic.Instances
public import ReasLib.Topology.Sheaf.OpenSubset
public import ReasLib.Topology.Sheaf.OpenClosed
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck
public import ReasLib.Topology.Sheaves.Types.Constant
public import ReasLib.Topology.Sheaves.Types.FilterGerm
public import ReasLib.Topology.Sheaves.Types.Sheafification
public import ReasLib.Topology.Sheaf.Types.Empty
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.Topology.Sheaf.Zero
public import ReasLib.Topology.Sheaf.ExtensionByInitial.Presentation
public import ReasLib.Topology.Sheaves.InverseLimit.System
public import ReasLib.Topology.Sober.Finite
public import ReasLib.Topology.Sheaves.Pointwise.DirectSum
public import ReasLib.Topology.Sheaves.Pointwise.SectionwiseDiscrete
public import ReasLib.Topology.Sheaves.ContinuousFunctions.Algebra
public import ReasLib.Topology.Sheaves.Ring.Pullback
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.GlobalSections
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Pointed.Kernel
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.Topology.Sheaf.Cohomology.Cech
public import ReasLib.Topology.Sheaf.Cohomology.CompactOpen.Difference
public import ReasLib.Topology.Sheaf.Cohomology.SpecializingPreimage
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Comparison
public import Mathlib.Topology.Separation.DisjointCover
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Exactness
public import ReasLib.Topology.Sheaves.Glue
public import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
public import ReasLib.Topology.OpenCover.LocallyFinite
public import ReasLib.Topology.Shrinking.PrescribedIntersections
public import ReasLib.Topology.Shrinking.RelativeTuplewise
public import ReasLib.Topology.Shrinking.Tuplewise
public import ReasLib.Topology.Sierpinski
public import ReasLib.Topology.Sober.Hausdorff
public import ReasLib.Topology.Sober.Kolmogorov
public import ReasLib.Topology.Sober.Subsingleton
public import ReasLib.Topology.Specialization.Dimension
public import Mathlib.Topology.ContinuousMap.T0Sierpinski
public import ReasLib.Topology.Stratification.Good
public import ReasLib.Topology.Stratification.Initial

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

Import `ReasLib.Topology` for the full index. To use one topic, choose a smaller
module from the imports above. The following examples cover common constructions.

### Topological spaces

- `ReasLib.Topology.CompactOpen.Refinement` provides finite compact-open refinements.
- `ReasLib.Topology.ConnectedComponents.Clopen` describes connected components using clopens.
- `ReasLib.Topology.Noetherian.Basic` covers local Noetherianity.
- `ReasLib.Topology.Shrinking.PrescribedIntersections` handles shrinkings with prescribed
  finite intersections.
- `ReasLib.Topology.LocallyClosed.Union.Finite` treats finite unions of locally closed sets.

### Categories of spaces

- `ReasLib.Topology.Category.ProfiniteGrp.Recognition` treats profinite-group presentations.
- `ReasLib.Topology.Category.Stonean.Minimal` provides minimal Stonean covers.
- `ReasLib.Topology.Category.GrpTopCat.Limits` constructs limits of topological group objects.

### Sheaves

- `ReasLib.Topology.Sheaf.OpenSubset` provides restriction to open subspaces.
- `ReasLib.Topology.Sheaves.Basis.Comparison` compares sheaves on a basis and on the space.
- `ReasLib.Topology.Sheaves.Glue` constructs sections from compatible families.
- `ReasLib.Topology.Sheaves.Types.FilterGerm` constructs filter-germ maps from stalks.
- `ReasLib.Topology.Sheaf.ExtensionByInitial.Presentation` treats presentations by extensions
  of constant sheaves on open subspaces.
- `ReasLib.Topology.Counterexamples.TwoClosedPoints.Sheaf` gives a two-closed-points
  counterexample.
-/
