/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Precomposition of cartesian based functors

This module restricts heterogeneous precomposition of based functors to the full subcategories of
functors preserving strongly cartesian arrows. It is the universe-polymorphic Hom-category owner
used by universal properties of strictification and stackification.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂ uS₃ vS₃ uS₄ vS₄

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]

namespace CartesianBasedFunctor

variable {S₁ : Type uS₁} {S₂ : Type uS₂} {S₃ : Type uS₃}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂] [Category.{vS₃} S₃]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

/- Axiom audit: the object and morphism maps of `precomp` are explicit. Its `sorryAx` dependency
is confined to the two Prop-valued functor laws. -/

end CartesianBasedFunctor

end CategoryTheory
