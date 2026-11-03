/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.AdjointFactorization.Presheaf
public import ReasLib.CategoryTheory.Fibered.CategoryHomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber homology for an adjoint factorization

For a morphism `g : X ⟶ Y` of fibered categories, the target leg of its adjoint factorization
organizes the comparison-index categories over `Y.total`. This file applies the bar fiber-homology
API to those fibers, functorially in a coefficient presheaf on `X.total`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.FiberedCategoryOver.AdjointFactorization

noncomputable section

universe u v w z

namespace CategoryTheory.FiberedCategoryOver.FiberHomology.AdjointFactorization

variable {B : Type u} [Category.{v} B]
variable {X Y : FiberedCategoryOver.{u, v, w, w} B}

variable (J : GrothendieckTopology Y.total)
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]

variable (K : GrothendieckTopology X.total)

end CategoryTheory.FiberedCategoryOver.FiberHomology.AdjointFactorization
