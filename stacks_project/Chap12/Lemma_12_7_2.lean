/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Exactness
import StacksCheckRecall

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable (F : A ⥤ B)

/- Lemma 12.7.2 [010N] (1): a left exact or right exact functor between
abelian categories is additive. -/

/- Lemma 12.7.2 [010N] (2): left exactness is detected on short exact
complexes by exactness of the image pair and monicity of its first map. -/

/- Lemma 12.7.2 [010N] (3): right exactness is detected on short exact
complexes by exactness of the image pair and epicity of its second map. -/

/- Lemma 12.7.2 [010N] (4): exactness is detected by sending every short
exact complex to an exact pair with monic first and epic second map. -/

end CategoryTheory
