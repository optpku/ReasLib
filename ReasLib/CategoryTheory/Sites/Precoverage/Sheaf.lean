/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Precoverage
public import ReasLib.CategoryTheory.Sites.EqualizerSheafCondition

@[expose] public section

universe u v

open CategoryTheory.Limits

namespace CategoryTheory.Precoverage

/-- A Type-valued presheaf satisfies the sheaf condition for a precoverage when the
canonical restriction fork of every selected covering family is an equalizer. -/
def IsSheafOfTypes {C : Type u} [Category.{v} C]
    (J : Precoverage C) [J.HasPullbacks] (P : Cᵒᵖ ⥤ Type (max u v)) : Prop :=
  ∀ {B : C} {I : Type (max u v)}
    (X : I → C) (π : (i : I) → X i ⟶ B)
    [(Presieve.ofArrows X π).HasPairwisePullbacks],
    Presieve.ofArrows X π ∈ J B →
      Nonempty (IsLimit (Equalizer.Presieve.Arrows.fork P X π))

end CategoryTheory.Precoverage
