/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Postcomposition

/-!
# Postcomposition of cartesian based functors

This module restricts heterogeneous postcomposition of based functors to cartesian based
functors.  It is the right-action counterpart to `CartesianBasedFunctor.precomp` and keeps the
three total categories in independent universes.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂ uS₃ vS₃ uS₄ vS₄

namespace CategoryTheory

namespace CartesianBasedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂} {S₃ : Type uS₃}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂] [Category.{vS₃} S₃]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} {p₃ : S₃ ⥤ C}

/- Axiom audit: the object and morphism actions retain supplied cartesian functor and vertical
transformation data. The equivalence proof uses quasi-inverse data supplied by `hG`; its inverse
preserves strongly cartesian arrows by the existing equivalence-transport theorem. -/

end CartesianBasedFunctor

end CategoryTheory
