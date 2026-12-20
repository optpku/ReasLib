/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise Kan extensions at image objects

For a fully faithful functor, the identity costructured or structured arrow computes the
pointwise left or right Kan-extension diagram at an object in the image. This file records the
resulting canonical isomorphisms and their compatibility with Mathlib's explicit pointwise Kan
extensions.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {H : Type u₃} [Category.{v₃} H]

namespace LeftKanExtension.AtImage

variable (L : C ⥤ D) (F : C ⥤ H)

/-- At an object in the image of a fully faithful functor, the value of the original functor is
canonically isomorphic to the colimit computing the pointwise left Kan extension. -/
@[stacks 018M "pointwise left Kan extension at an image object"]
noncomputable def iso [L.Full] [L.Faithful] (X : C) :
    F.obj X ≅ colimit (CostructuredArrow.proj L (L.obj X) ⋙ F) :=
  @asIso H _ _ _
    (colimit.ι (CostructuredArrow.proj L (L.obj X) ⋙ F)
      (CostructuredArrow.mk (𝟙 (L.obj X))))
    (isIso_ι_of_isTerminal
      (CostructuredArrow.mkIdTerminal (S := L) (Y := X)) _)

end LeftKanExtension.AtImage

namespace RightKanExtension.AtImage

variable (L : C ⥤ D) (F : C ⥤ H)

/-- At an object in the image of a fully faithful functor, the limit computing the pointwise right
Kan extension is canonically isomorphic to the value of the original functor. -/
@[stacks 0184 "pointwise right Kan extension at an image object"]
noncomputable def iso [L.Full] [L.Faithful] (X : C) :
    limit (StructuredArrow.proj (L.obj X) L ⋙ F) ≅ F.obj X :=
  @asIso H _ _ _
    (limit.π (StructuredArrow.proj (L.obj X) L ⋙ F)
      (StructuredArrow.mk (𝟙 (L.obj X))))
    (isIso_π_of_isInitial
      (StructuredArrow.mkIdInitial (T := L) (Y := X)) _)

end RightKanExtension.AtImage

end CategoryTheory.Functor
