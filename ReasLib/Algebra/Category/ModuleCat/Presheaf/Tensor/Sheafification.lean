/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Bilinear.LocallyBijective
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Sheafification of tensor products of locally bijective maps

The inverse is constructed by bilinear local descent into the actual associated
sheaf and then by the existing ordinary sheafification adjunction.  This module
does not use a monoidal structure on sheaves of modules or assume an inverse to
the tensor map.  Its inverse laws are Prop proof debt.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J CommRingCat.{w})
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]

local notation "a" =>
  (sheafification (R := Sheaf.ringSheafOfComm R) (𝟙 (ringPresheaf R.obj)))
local notation "adj" =>
  (sheafificationAdjunction (R := Sheaf.ringSheafOfComm R)
    (𝟙 (ringPresheaf R.obj)))

/-- The target sheaf condition is obtained from the actual associated sheaf,
including the identity restriction of scalars in the adjunction's right adjoint. -/
private theorem associatedTarget_isSheaf
    (P : PresheafOfModules.{w} (ringPresheaf R.obj)) :
    Presieve.IsSheaf J
      (((SheafOfModules.forget (Sheaf.ringSheafOfComm R) ⋙
          restrictScalars (𝟙 (ringPresheaf R.obj))).obj ((a).obj P)).presheaf ⋙
        forget AddCommGrpCat.{w}) := by
  change Presieve.IsSheaf J (((a).obj P).val.presheaf ⋙ forget AddCommGrpCat.{w})
  exact (isSheaf_iff_isSheaf_of_type J _).1
    (Presheaf.isSheaf_comp_of_isSheaf J _ (forget AddCommGrpCat.{w})
      ((a).obj P).isSheaf)

variable {F₁ F₂ G₁ G₂ : PresheafOfModules.{w} (ringPresheaf R.obj)}

end PresheafOfModules
