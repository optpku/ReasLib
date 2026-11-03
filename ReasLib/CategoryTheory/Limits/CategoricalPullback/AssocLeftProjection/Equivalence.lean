/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.AssocLeftProjection.Computations

/-!
# The left-projection reassociation equivalence

Assembly and component API for the equivalence `K ⊡ (π₁ F G) ≌ (K ⋙ F) ⊡ G`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory

universe vA' vA vB vD
universe uA' uA uB uD

namespace Limits.CategoricalPullback.LeftProjection

variable {A₀' : Type uA'} [Category.{vA'} A₀']
variable {A₀ : Type uA} [Category.{vA} A₀]
variable {B₀ : Type uB} [Category.{vB} B₀]
variable {D₀ : Type uD} [Category.{vD} D₀]

variable (K : A₀' ⥤ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace EquivalenceImplementation

end EquivalenceImplementation

namespace equivalence

end equivalence

namespace forward

end forward

namespace inverse

end inverse

end Limits.CategoricalPullback.LeftProjection

end CategoryTheory
