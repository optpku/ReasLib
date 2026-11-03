/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Tactic.CrossRefAttribute

/-!
# Diagonal biproduct functors

For a fixed indexing type `J`, this file packages the biproduct of a constant `J`-indexed
family as an endofunctor.  The hypotheses are deliberately objectwise: only the constant
biproducts used by the construction are required.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Limits.biproduct

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable (J : Type w) [∀ X : C, HasBiproduct (fun _ : J ↦ X)]

end CategoryTheory.Limits.biproduct
