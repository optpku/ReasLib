/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Limit.QcqsAffine.BaseChange.DerivedHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Operations

@[expose] public section

/-!
# Colimits of categories of relatively perfect objects

The category at each stage is the full subcategory cut out by
`RingedSpace.ModuleDerived.perfectOver` for the corresponding relative structure morphism.
The category-colimit assertion is expressed operationally by descent of objects up to
isomorphism and by the canonical filtered-colimit property for morphisms.
-/

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

attribute [local instance 2000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

namespace AlgebraicGeometry.Scheme.Limit.QcqsAffineLimit

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {D : OrderDual I ⥤ Scheme.{u}}
variable [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

/-- The relative structure morphism from a base-changed stage to its stage of the base
diagram. -/
noncomputable abbrev stageRelative
    (s : QcqsAffineLimit D) {X₀ : Scheme.{u}}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base))
    (j : (Over (OrderDual.toDual s.base))ᵒᵖ) :
    (Scheme.baseChangeOverDiagram D (OrderDual.toDual s.base) x₀).obj j.unop ⟶
      D.obj j.unop.left :=
  pullback.fst (D.map j.unop.hom) x₀

/-- The relative structure morphism from the base-changed limit to the limiting scheme. -/
noncomputable abbrev limitRelative
    (s : QcqsAffineLimit D) {X₀ : Scheme.{u}}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base)) :
    (Scheme.baseChangeOverCone D s.limitCone.cone
      (OrderDual.toDual s.base) x₀).pt ⟶ (s.limitCone.cone).pt :=
  pullback.fst (s.limitCone.cone.π.app (OrderDual.toDual s.base)) x₀

/-- The canonical morphism from the base-changed limit to a stage in the cofinal tail. -/
noncomputable abbrev limitToStage
    (s : QcqsAffineLimit D) {X₀ : Scheme.{u}}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base))
    (j : (Over (OrderDual.toDual s.base))ᵒᵖ) :
    (Scheme.baseChangeOverCone D s.limitCone.cone
      (OrderDual.toDual s.base) x₀).pt ⟶
      (Scheme.baseChangeOverDiagram D (OrderDual.toDual s.base) x₀).obj j.unop :=
  (Scheme.baseChangeOverCone D s.limitCone.cone
    (OrderDual.toDual s.base) x₀).π.app j.unop

namespace IsPerfectOverCategoryColimit

end IsPerfectOverCategoryColimit

end AlgebraicGeometry.Scheme.Limit.QcqsAffineLimit
