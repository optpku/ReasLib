/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Order.WithBotTop
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.ResidueFieldTrdeg
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints
public import ReasLib.Topology.Sober.IrreducibleComponent
public import ReasLib.Topology.KrullDimension.Local
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import ReasLib.Algebra.Category.Module.Internal.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import Mathlib.RingTheory.Henselian
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Sections
public import ReasLib.RingTheory.Henselian.Henselization.Presentation.PointedEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Spectrum
public import ReasLib.Algebra.Category.Ring.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.CommutativeRingView
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.ChartPullback
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction.AffineFraction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.RingTheory.KrullDimension.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.ResidualConstruction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.UnitDenominators
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Inverse
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit

/-!
# Restriction of operational Chow cohomology of algebraic spaces

A morphism of good algebraic spaces over `B` induces a contravariant
`ℤ`-algebra map on operational Chow cohomology by reindexing cap families
along the test composition `X' ⟶ X ⟶ Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.OperationalChow

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 

section Restrict

variable {X Y : AlgebraicSpace S} (pY : Y ⟶ B) (f : X ⟶ Y)
  [QuasiSeparated pY] [LocallyOfFiniteType pY]
  [QuasiSeparated (f ≫ pY)] [LocallyOfFiniteType (f ≫ pY)]

/-- Quasi-separation of a good test over `X` transports along associativity to
the reindexed test over `Y`. -/
instance instQuasiSeparated_restrictTest {X' : AlgebraicSpace S} (h : X' ⟶ X)
    [QuasiSeparated (h ≫ (f ≫ pY))] :
    QuasiSeparated ((h ≫ f) ≫ pY) := by
  simpa only [Category.assoc] using
    (inferInstance : QuasiSeparated (h ≫ (f ≫ pY)))

/-- Local finite type of a good test over `X` transports along associativity to
the reindexed test over `Y`. -/
instance instLocallyOfFiniteType_restrictTest {X' : AlgebraicSpace S}
    (h : X' ⟶ X) [LocallyOfFiniteType (h ≫ (f ≫ pY))] :
    LocallyOfFiniteType ((h ≫ f) ≫ pY) := by
  simpa only [Category.assoc] using
    (inferInstance : LocallyOfFiniteType (h ≫ (f ≫ pY)))

end Restrict

-- Comparing the two associations of the composite unfolds the graded ring instances.

end AlgebraicGeometry.AlgebraicSpace.OperationalChow
