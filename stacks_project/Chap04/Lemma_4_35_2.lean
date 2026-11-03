/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Pseudofunctor

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

/- Lemma 4.35.2 (1): a functor is fibred in groupoids exactly when it is fibred and every
standard fibre is a groupoid. -/

/- Lemma 4.35.2 (2): every total morphism of a category fibred in groupoids is strongly
cartesian over its image. -/

/- Lemma 4.35.2 (3): the canonical fibre pseudofunctor of a chosen cleavage on a category fibred
in groupoids is groupoid-valued. -/

end CategoryTheory
