/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
# Diagonal product functors

For a fixed indexing type `J`, this file packages the product of a constant `J`-indexed
family as an endofunctor.  It assumes only the constant products used by the construction,
rather than products of every `J`-indexed family.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Limits.Pi

variable {C : Type u} [Category.{v} C]
variable (J : Type w) [∀ X : C, HasProduct (fun _ : J ↦ X)]

end CategoryTheory.Limits.Pi
