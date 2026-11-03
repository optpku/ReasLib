/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.JordanHolder
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A : C}

/- Lemma 12.9.7 (Jordan-Hölder): the factors of two composition series from `0` to `A` agree up
to permutation and isomorphism. -/

/- Equal-endpoint series are supported directly, without forcing the endpoints to be `⊥` and `⊤`. -/

