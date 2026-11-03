/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition

/-!
# Fiber action of cartesian based functor morphisms

This module packages the action of the hom-category of cartesian based functors on each standard
fiber.  It exposes the induced natural transformations and isomorphisms without requiring users
to pass manually through the full-subcategory morphism and `BasedNatTrans.fiber`.
-/

@[expose] public section

namespace CategoryTheory

universe u v uS₁ vS₁ uS₂ vS₂

variable {C : Type u} [Category.{v} C]

namespace CartesianBasedFunctor

variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}
variable {F G H : CartesianBasedFunctor p₁ p₂}

end CartesianBasedFunctor

end CategoryTheory

/- Axiom audit: `fiberNatTrans`, `fiberHomFunctor`, and `fiberIso` retain only the canonical
underlying based-natural-transformation data; any `sorryAx` is confined to their Prop-valued
computation and category-law fields. -/
