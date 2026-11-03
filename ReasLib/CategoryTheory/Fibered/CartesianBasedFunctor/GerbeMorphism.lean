/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.HomPresheaf.LocallySurjective
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.LocalEquivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gerbe morphisms of heterogeneous fibred projections

The gerbe-morphism property only uses a cartesian functor over a site: it is local essential
surjectivity on fiber objects together with local surjectivity on the minimally lifted canonical
Hom-presheaves. Neither a common universe for the total categories nor stack or groupoid
hypotheses belong to its owner.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} [p₁.IsFibered] [p₂.IsFibered]

namespace CartesianBasedFunctor

end CartesianBasedFunctor

end CategoryTheory
