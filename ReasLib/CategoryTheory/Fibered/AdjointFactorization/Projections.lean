/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition

/-!
# Endpoint projections for adjoint factorization

The intermediate vertical-comma category has canonical source and target legs.
This leaf owns their fibredness and objectwise computation rules.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open scoped Bicategory

universe u v w

namespace CategoryTheory.FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, w} C}

noncomputable section

namespace AdjointFactorization

private theorem stronglyCartesian_over_map {S : Type*} [Category* S] (p : S ⥤ C)
    {U V : C} (f : U ⟶ V) {a b : S} (φ : a ⟶ b)
    (hφ : p.IsStronglyCartesian f φ) : p.IsStronglyCartesian (p.map φ) φ := by
  cases hφ.toIsHomLift
  exact hφ

end AdjointFactorization

end

end CategoryTheory.FiberedCategoryOver
