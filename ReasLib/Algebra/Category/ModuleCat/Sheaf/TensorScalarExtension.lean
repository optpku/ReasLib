/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Coefficient presheaves for tensor scalar extension

A presheaf of rings with commutative section rings can be viewed as a presheaf of
commutative rings, with the same ring operations and restriction maps. Morphisms
of ring presheaves lift to these commutative views, providing coefficient maps
for the tensor construction. The identity morphism of a coefficient sheaf is
locally injective and locally surjective.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe c v u

namespace SheafOfModules.TensorScalarExtension
variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}

/-- A commutative view of the same ring operations; only the commutativity law is added. -/
def commView (R : Cᵒᵖ ⥤ RingCat.{u})
    (hR : ∀ U (x y : R.obj U), x * y = y * x) : Cᵒᵖ ⥤ CommRingCat.{u} where
  obj U := @CommRingCat.of (R.obj U) { (inferInstance : Ring (R.obj U)) with mul_comm := hR U }
  map {U V} f := @CommRingCat.ofHom
    (R.obj U) (R.obj V)
    { (inferInstance : Ring (R.obj U)) with mul_comm := hR U }
    { (inferInstance : Ring (R.obj V)) with mul_comm := hR V } (R.map f).hom
  map_id U := by apply CommRingCat.hom_ext; exact congrArg RingCat.Hom.hom (R.map_id U)
  map_comp f g := by apply CommRingCat.hom_ext; exact congrArg RingCat.Hom.hom (R.map_comp f g)

/-- Forgetting the commutative view recovers precisely the original ring presheaf. -/
theorem commView_forget (R : Cᵒᵖ ⥤ RingCat.{u})
    (hR : ∀ U (x y : R.obj U), x * y = y * x) :
    commView R hR ⋙ forget₂ CommRingCat RingCat = R := rfl

/-- The original ring map between the commutative views. -/
def commMap {R R' : Cᵒᵖ ⥤ RingCat.{u}} (α : R ⟶ R')
    (hR : ∀ U (x y : R.obj U), x * y = y * x)
    (hR' : ∀ U (x y : R'.obj U), x * y = y * x) :
    commView R hR ⟶ commView R' hR' where
  app U := @CommRingCat.ofHom (R.obj U) (R'.obj U)
    { (inferInstance : Ring (R.obj U)) with mul_comm := hR U }
    { (inferInstance : Ring (R'.obj U)) with mul_comm := hR' U } (α.app U).hom
  naturality _ _ f := by
    apply CommRingCat.hom_ext
    exact congrArg RingCat.Hom.hom (α.naturality f)

variable {R R' : Sheaf J RingCat.{u}} (α : R ⟶ R')
variable (hR : ∀ U (x y : R.obj.obj U), x * y = y * x)
variable (hR' : ∀ U (x y : R'.obj.obj U), x * y = y * x)
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The identity coefficient morphism is locally injective. -/
instance identityLocallyInjective : Presheaf.IsLocallyInjective J (𝟙 R'.obj) :=
  Presheaf.isLocallyInjective_of_injective J (𝟙 R'.obj) (fun _ ↦ Function.injective_id)

/-- The identity coefficient morphism is locally surjective. -/
instance identityLocallySurjective : Presheaf.IsLocallySurjective J (𝟙 R'.obj) :=
  Presheaf.isLocallySurjective_of_surjective J (𝟙 R'.obj) (fun _ ↦ Function.surjective_id)

end SheafOfModules.TensorScalarExtension
