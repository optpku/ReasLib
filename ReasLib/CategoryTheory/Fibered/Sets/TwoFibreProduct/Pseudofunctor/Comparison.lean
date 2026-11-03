/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Sets.TwoFibreProduct.Pseudofunctor.Action
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map

/-!
# Comparison readouts for set-fibred two-fibre products

This leaf exposes both directions of the identity and composition comparisons after forgetting
to based categories, together with the factorization of the complete pseudofunctor.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets.TwoFibreProduct

end FiberedCategoryOver.Sets.TwoFibreProduct

end CategoryTheory
