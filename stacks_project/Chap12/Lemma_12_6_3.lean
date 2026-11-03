/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Extension.Classification
import StacksCheckRecall

@[expose] public section

universe w v u

namespace CategoryTheory

open Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A A' B B' : C}
variable (a : A ⟶ A') (b : B' ⟶ B)

/- Lemma 12.6.3 [010L] (1): Baer sum makes extension classes an
additive commutative group. -/

/- Lemma 12.6.3 [010L] (2): pullback is additive in the right endpoint. -/

/- Lemma 12.6.3 [010L] (3): pushout is additive in the left endpoint. -/

/- Lemma 12.6.3 [010L] (4): the canonical forward comparison is additive. -/

/- Lemma 12.6.3 [010L] (5): this additive comparison is bijective. -/

end CategoryTheory
