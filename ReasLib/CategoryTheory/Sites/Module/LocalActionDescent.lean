/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent

/-!
# Descent of locally specified scalar actions

A locally terminal presheaf indexes local scalar actions on a given additive sheaf. The global
scalar function is the sheaf amalgamation of those local actions. The additive carrier and
restriction maps remain those of the given sheaf.
-/

@[expose] public section

open CategoryTheory Opposite
noncomputable section
universe u v w

namespace CategoryTheory.Sheaf.LocalActionDescent

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (R : Sheaf J RingCat.{w}) (F : Sheaf J AddCommGrpCat.{w})
variable (P : Cᵒᵖ ⥤ Type w)

/-- Ring sections together with additive sections, before choosing a local chart. -/
def pairs : Cᵒᵖ ⥤ Type w where
  obj T := R.obj.obj T × F.obj.obj T
  map f := TypeCat.ofHom fun x ↦ (R.obj.map f x.1, F.obj.map f x.2)
  map_id T := by ext x <;> simp
  map_comp f g := by ext x <;> simp

/-- Concrete local scalar functions and their correct laws. The input is local operation data,
not a global module or an assertion that one exists. -/
structure LocalAction where
  smul : ∀ T : Cᵒᵖ, P.obj T → R.obj.obj T → F.obj.obj T → F.obj.obj T
  naturality : ∀ {T V : Cᵒᵖ} (f : T ⟶ V) (i : P.obj T)
    (r : R.obj.obj T) (x : F.obj.obj T),
    F.obj.map f (smul T i r x) = smul V (P.map f i) (R.obj.map f r) (F.obj.map f x)
  one_smul : ∀ T i x, smul T i 1 x = x
  mul_smul : ∀ T i r s x, smul T i (r * s) x = smul T i r (smul T i s x)
  smul_add : ∀ T i r x y, smul T i r (x + y) = smul T i r x + smul T i r y
  smul_zero : ∀ T i r, smul T i r 0 = 0
  add_smul : ∀ T i r s x, smul T i (r + s) x = smul T i r x + smul T i s x
  zero_smul : ∀ T i x, smul T i 0 x = 0

variable (A : LocalAction J R F P)

end CategoryTheory.Sheaf.LocalActionDescent
