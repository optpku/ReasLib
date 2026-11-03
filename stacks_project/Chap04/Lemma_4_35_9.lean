/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Fibered.Groupoids.FiberwiseEquivalence

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

namespace FiberedCategoryOver.Groupoids

variable (F : X ⟶ Y)

/- Lemma 4.35.9 (1): a functor over `C` between categories fibred in groupoids is faithful if and
only if every induced fibre functor is faithful. -/

/- Lemma 4.35.9 (2): it is fully faithful if and only if every induced fibre functor is fully
faithful. -/

/- Lemma 4.35.9 (3): its total functor is an equivalence if and only if every induced fibre
functor is an equivalence. -/

/- Lemma 4.35.9 (4): an equivalence of total categories upgrades to a bicategorical equivalence
over `C` whose forward `1`-morphism is the supplied morphism. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory
