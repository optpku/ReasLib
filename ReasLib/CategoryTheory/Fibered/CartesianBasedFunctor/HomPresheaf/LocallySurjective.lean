/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.HomPresheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homwise local surjectivity for heterogeneous cartesian functors

This file owns the site-local surjectivity condition on the minimally lifted Hom-presheaf maps of
a universe-polymorphic cartesian based functor. Fixed-universe fibred categories and structured
stack layers expose this property only through their underlying cartesian based functors.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

open scoped CategoryTheory.Bicategory

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} [p₁.IsFibered] [p₂.IsFibered]

namespace CartesianBasedFunctor

namespace Homwise

end Homwise

end CartesianBasedFunctor

end CategoryTheory
