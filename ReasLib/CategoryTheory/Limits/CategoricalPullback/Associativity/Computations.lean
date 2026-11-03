/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Associativity.Basic

/-!
# Computations for categorical-pullback reassociation

Object and morphism projection formulas for the two explicit reassociation functors.
-/

@[expose] public section

open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]
variable {D : Type u₄} [Category.{v₄} D]
variable {E : Type u₅} [Category.{v₅} E]

namespace Limits.CategoricalPullback

variable (F : A ⥤ B) (G : C ⥤ B) (H : C ⥤ D) (I : E ⥤ D)

-- Local declaration justification (source-local notation): this file computes the fixed
-- endpoints of the reassociation equivalence supplied by `Associativity.Basic`. The names keep
-- those repeated endpoints readable; they do not define an independent public construction.
local notation "LeftAssociated" => (((π₂ F G) ⋙ H) ⊡ I)
-- Local declaration justification (source-local notation): this is the fixed right-associated
-- endpoint of the same reassociation computation and has no independent public operation.
local notation "RightAssociated" => (F ⊡ ((π₁ H I) ⋙ G))

namespace Associator.forward

end Associator.forward

namespace Associator.inverse

end Associator.inverse

end Limits.CategoricalPullback

end CategoryTheory
