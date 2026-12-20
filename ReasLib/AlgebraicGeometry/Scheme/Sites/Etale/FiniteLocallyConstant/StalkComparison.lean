/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.FiniteCarrierInverse
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite.UnderlyingModule
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Specified stalk comparisons for the finite module-sheaf inverse

Representable germs are evaluated at their pointing. The inverse sends a point
to the identity germ. Sheafification and the set-level equivalence then supply
the concrete carrier maps for the module counit and sheaf unit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
open CategoryTheory.Action.ModuleCat
open scoped FintypeCatDiscrete

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.ModuleSheafInverse

variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)

/-- The inverse representable-fiber map sends a point to the germ of the identity section. -/
def pointToRepresentableFiber (Y : X.Etale) :
    ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y) ⟶
      (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj (uliftYoneda.{u + 1}.obj Y) :=
  TypeCat.ofHom fun s ↦
    (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber Y s.down
      (uliftYoneda.{u + 1}.obj Y) (ULift.up (𝟙 Y))

variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]

variable (Λ : Type v) [Ring Λ] [Small.{u + 1} Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- Forgetting modules preserves the smaller filtered colimits used by the site point. -/
instance forgetModule_preservesPointColimits :
    PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) := by
  let T := Shrink.{u + 1} Λ
  let e : T ≃+* Λ := Shrink.ringEquiv Λ
  let F : ModuleCat.{u + 1} Λ ⥤ ModuleCat.{u + 1} T :=
    ModuleCat.restrictScalars e.toRingHom
  let E : ModuleCat.{u + 1} Λ ≌ ModuleCat.{u + 1} T :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  letI : F.IsEquivalence := E.isEquivalence_functor
  letI : PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{u + 1} T)) :=
    ModuleCat.FilteredColimits.forget_preservesFilteredColimits
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u + 1} T)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  letI : PreservesFilteredColimitsOfSize.{u, u} F :=
    { preserves_filtered_colimits := fun J _ _ ↦
        E.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape }
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (F ⋙ CategoryTheory.forget (ModuleCat.{u + 1} T)) :=
    Limits.comp_preservesFilteredColimits F (CategoryTheory.forget (ModuleCat.{u + 1} T))
  exact inferInstanceAs (PreservesFilteredColimitsOfSize.{u, u}
    (F ⋙ CategoryTheory.forget (ModuleCat.{u + 1} T)))

/-- The actual module fiber has the same carrier as the fiber of its underlying presheaf. -/
def moduleFiberForgetEquiv (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (StalkRepresentation.stalk Λ xbar).obj F ≃
      (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj
        (F.obj ⋙ CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
  (((GeometricPoint.toSmallEtalePoint xbar).presheafFiberCompIso
    (CategoryTheory.forget (ModuleCat.{u + 1} Λ))).app F.obj).symm.toEquiv

end AlgebraicGeometry.Scheme.ModuleSheafInverse
namespace AlgebraicGeometry.Scheme.ModuleSheafInverse
variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

end AlgebraicGeometry.Scheme.ModuleSheafInverse
namespace AlgebraicGeometry.Scheme.ModuleSheafInverse
variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
/-- The underlying set sheaf of a module sheaf, retaining the exact presheaf maps. -/
def underlyingSheaf (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    Sheaf X.smallEtaleTopology (Type (u + 1)) :=
  ⟨F.obj ⋙ CategoryTheory.forget (ModuleCat.{u + 1} Λ),
    (Presheaf.isSheaf_iff_isSheaf_forget X.smallEtaleTopology F.obj
      (CategoryTheory.forget (ModuleCat.{u + 1} Λ))).mp F.property⟩

/-- Finite coefficients make the underlying sheaf of a finite-type local system finite. -/
theorem underlyingSheaf_finite
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    Sheaf.IsFiniteLocallyConstant (underlyingSheaf Λ F.obj) := by
  letI : Sheaf.IsFiniteTypeLocallyConstantModule F.obj := F.property
  exact Sheaf.IsFiniteTypeLocallyConstantModule.underlying_isFiniteLocallyConstant F.obj

/-- The actual finite underlying set sheaf used by the set-level unit. -/
def underlyingFiniteSheaf
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    (Sheaf.finiteLocallyConstant X.smallEtaleTopology).FullSubcategory :=
  ⟨underlyingSheaf Λ F.obj, underlyingSheaf_finite Λ F⟩

/-- A finite-set isomorphism with its forward and inverse functions explicitly supplied. -/
def finiteSetIso {A B : FintypeCat.{u}} (e : A ≃ B) : A ≅ B where
  hom := FintypeCat.homMk e
  inv := FintypeCat.homMk e.symm
  hom_inv_id := by
    apply FintypeCat.hom_ext
    intro a
    exact e.symm_apply_apply a
  inv_hom_id := by
    apply FintypeCat.hom_ext
    intro b
    exact e.apply_symm_apply b

end AlgebraicGeometry.Scheme.ModuleSheafInverse
