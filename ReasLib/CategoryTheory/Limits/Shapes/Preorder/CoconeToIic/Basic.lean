/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg

/-!
# Extending a preorder diagram through a closed cut

Given a functor on `Set.Iio j` and a cocone over it, this file constructs the
functor on `Set.Iic j` obtained by adjoining the cocone point.  Equivalent
maximal indices in a preorder are all sent to the same point, so no
antisymmetry or linearity assumption is needed.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Limits.Cocone

open Category

variable {C : Type u} [Category.{v} C]
variable {I : Type w} [Preorder I]
variable {j : I} {F : Set.Iio j ⥤ C}

namespace toIic

/-- The object of the closed extension at one preorder index. -/
noncomputable def obj (c : Cocone F) (i : I) : C :=
  open Classical in
  if hi : i < j then F.obj ⟨i, hi⟩ else c.pt

/-- The canonical comparison with the original object below the cut. -/
noncomputable def objIso (c : Cocone F) (i : I) (hi : i < j) :
    obj c i ≅ F.obj ⟨i, hi⟩ :=
  open Classical in
  eqToIso (dite_eq_left hi)

/-- The canonical comparison with the cocone point at an index that is not
strictly below the cut. -/
noncomputable def objIsoPt (c : Cocone F) (i : I) (hi : ¬ i < j) :
    obj c i ≅ c.pt :=
  open Classical in
  eqToIso (dite_eq_right hi)

/-- The morphism of the closed extension along one preorder comparison. -/
noncomputable def map (c : Cocone F) (i₁ i₂ : I) (h₁₂ : i₁ ≤ i₂) :
    obj c i₁ ⟶ obj c i₂ :=
  open Classical in
  if h₂ : i₂ < j then
    (objIso c i₁ (lt_of_le_of_lt h₁₂ h₂)).hom ≫
      F.map (homOfLE h₁₂) ≫ (objIso c i₂ h₂).inv
  else if h₁ : i₁ < j then
    (objIso c i₁ h₁).hom ≫ c.ι.app ⟨i₁, h₁⟩ ≫
      (objIsoPt c i₂ h₂).inv
  else
    (objIsoPt c i₁ h₁).hom ≫ (objIsoPt c i₂ h₂).inv

end toIic

end CategoryTheory.Limits.Cocone
