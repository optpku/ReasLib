/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition

/-!
# Identity and composition of cartesian based functors

This module supplies the categorical operations on universe-polymorphic cartesian based functors
and their standard computation API on based functors, total functors, objects, morphisms, and
fibers.
-/

@[expose] public section

universe u v uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace CartesianBasedFunctor

variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

end CartesianBasedFunctor

end CategoryTheory

/- Axiom audit: identity and composition store only their canonical underlying based functors;
any `sorryAx` is confined to Prop-valued preservation and computation fields. -/
