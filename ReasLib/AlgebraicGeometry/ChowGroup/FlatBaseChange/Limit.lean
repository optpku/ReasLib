/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Over.BaseChange
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.FlatCompatibility
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Topology.Noetherian.Basic
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Topology.MinimalSpecialization
public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Spectral.ConstructibleTopology
import ReasLib.AlgebraicGeometry.Scheme.Topology.Valuation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Over.BaseChange
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Continuity diagrams for cycles and Chow groups

This module constructs the canonical directed diagrams, cocones, and comparison
morphisms associated to a compatible inverse system of base schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChowLimit

variable {I : Type u} [Preorder I]
variable {S : Scheme.{u}} [hS_catenary : UniversallyCatenary S]
variable (D : OrderDual I ⥤ Scheme.{u})
variable (t : D ⟶ (Functor.const (OrderDual I)).obj S)
variable (δ : S → ℤ) [hδ : IsDimensionFunction δ]

/-- The structure morphism from a stage of the inverse system to `S`. -/
abbrev stageMap (i : I) : D.obj (OrderDual.toDual i) ⟶ S :=
  t.app (OrderDual.toDual i)

/-- The dimension function on a stage is the composite of its structure map with the
dimension function on the base. -/
def stageDimension (i : I) : D.obj (OrderDual.toDual i) → ℤ :=
  fun x ↦ δ (stageMap D t i x)

/-- The base change of an `S`-scheme to the stage indexed by `i`. -/
noncomputable abbrev stageBaseChange (X : Over S) (i : I) :
    Over (D.obj (OrderDual.toDual i)) :=
  (Over.pullback (stageMap D t i)).obj X

/-- The base change of an `S`-scheme to the limiting scheme. -/
noncomputable abbrev limitBaseChange {S' : Scheme.{u}} (g : S' ⟶ S) (X : Over S) : Over S' :=
  (Over.pullback g).obj X

variable [hD_catenary : ∀ i : OrderDual I, UniversallyCatenary (D.obj i)]
variable [hD_dimension : ∀ i : I, IsDimensionFunction (stageDimension D t δ i)]
variable [hstage_flat : ∀ i : I, Flat (stageMap D t i)]
variable (X : Over S) [hX_finite : Scheme.Hom.FiniteType X.hom]
variable (k : ℤ)

variable [htransition_flat : ∀ (i j : I) (h : i ≤ j), Flat (D.map (homOfLE h))]
variable (htransition : ∀ (i j : I) (h : i ≤ j),
  @Scheme.Hom.IsDimensionFunctionCompatible
    (D.obj (OrderDual.toDual i)) (D.obj (OrderDual.toDual j))
    (hD_catenary _) (hD_catenary _) (D.map (homOfLE h)) (htransition_flat i j h)
    (stageDimension D t δ i) (hD_dimension i)
    (stageDimension D t δ j) (hD_dimension j) 0)

variable (c : Cone D) (g : c.pt ⟶ S) [hc_catenary : UniversallyCatenary c.pt]
variable [hg_flat : Flat g]
variable (δ' : c.pt → ℤ) [hδ' : IsDimensionFunction δ']
variable (hπ : c.π ≫ t = (Functor.const (OrderDual I)).map g)

/-- The morphism from the limiting scheme to a stage. -/
abbrev coneMap (i : I) : c.pt ⟶ D.obj (OrderDual.toDual i) :=
  c.π.app (OrderDual.toDual i)

section CompatibleLegs

variable [hleg_flat : ∀ i : I, Flat (coneMap D c i)]
variable (hleg : ∀ i : I,
  @Scheme.Hom.IsDimensionFunctionCompatible (D.obj (OrderDual.toDual i)) c.pt
    (hD_catenary _) hc_catenary (coneMap D c i) (hleg_flat i)
    (stageDimension D t δ i) (hD_dimension i) δ' hδ' 0)

end CompatibleLegs

variable [hI_nonempty : Nonempty I] [hI_directed : IsDirected I (· ≤ ·)]
variable (hc : IsLimit c)
variable [hD_affine : ∀ i : I, IsAffineHom (stageMap D t i)]
variable (hcompat : g.IsDimensionFunctionCompatible δ δ' 0)
variable (hstage : ∀ i : I,
  @Scheme.Hom.IsDimensionFunctionCompatible S (D.obj (OrderDual.toDual i))
    hS_catenary (hD_catenary _) (stageMap D t i) (hstage_flat i)
    δ hδ (stageDimension D t δ i) (hD_dimension i) 0)

variable [hX_compact : CompactSpace X.left]

include hX_compact

end AlgebraicGeometry.ChowLimit
