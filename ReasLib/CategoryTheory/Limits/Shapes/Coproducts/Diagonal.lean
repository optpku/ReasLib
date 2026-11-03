/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
# Diagonal coproduct functors

For a fixed indexing type `J`, this file packages the coproduct of a constant `J`-indexed
family as an endofunctor.  It assumes only the constant coproducts used by the construction,
rather than coproducts of every `J`-indexed family.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Limits.Sigma

variable {C : Type u} [Category.{v} C]
variable (J : Type w) [∀ X : C, HasCoproduct (fun _ : J ↦ X)]

end CategoryTheory.Limits.Sigma
