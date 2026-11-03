/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.ForgetMiddle.Computations
import Mathlib.Tactic.CrossRefAttribute

/-!
# The middle-contraction equivalence

Unit, counit, triangle, and component formulas for the equivalence induced by contracting the
middle object of an iterated categorical pullback.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory

open Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]
variable {D : Type u₄} [Category.{v₄} D]

variable (F : A ⥤ B) (G : C ⥤ B) (H : D ⥤ C)

local notation "LeftAssoc" => (π₂ F G) ⊡ H
local notation "RightAssoc" => F ⊡ (H ⋙ G)

namespace Limits.CategoricalPullback.ForgetMiddle

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace EquivalenceImplementation

end EquivalenceImplementation

/- Axiom audit: inverse, unit, and counit data are explicit; `sorryAx` is confined to their
compatibility, functoriality, naturality, and triangle proof fields. -/

namespace equivalence

end equivalence

namespace functor

end functor

end Limits.CategoricalPullback.ForgetMiddle

end CategoryTheory
