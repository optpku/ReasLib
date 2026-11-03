/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FreeForgetResolution.Generators.FiniteSums
import StacksCheckRecall

@[expose] public section

/-!
@stack 0G5U

# Low-degree maps in the free-module resolution

This file is the source-facing facade for Example 14.34.6.  The canonical maps, their
generator formulas, and the finite-sum corollaries are owned by
`CategoryTheory.ModuleCat.FreeForgetResolution`.
-/

open CategoryTheory
open scoped CategoryTheory.IteratedEndofunctor

universe u uι uκ

noncomputable section

namespace CategoryTheory.ModuleCat.FreeForgetResolution

variable (R : Type u) [Ring R] (M : ModuleCat.{u} R)
variable {I : Type uι} {J : I → Type uκ} [Fintype I] [∀ i, Fintype (J i)]
variable (r : I → R) (s : ∀ i, J i → R) (m : ∀ i, J i → M)
variable (x : (functor R).obj M)

#check (face R 0 (1 : Fin 2) : (functor R) ⁺⦋1⦌ ⟶ (functor R) ⁺⦋0⦌)
#check (degeneracy R 1 (1 : Fin 2) : (functor R) ⁺⦋1⦌ ⟶ (functor R) ⁺⦋2⦌)

/- Example 14.34.6 (1): the zeroth face flattens both free-module layers and multiplies their
coefficients. -/

/- Example 14.34.6 (2): the first face evaluates the inner free-module layer. -/

/- Example 14.34.6 (3): the zeroth degeneracy inserts an outer free-module bracket. -/

/- Example 14.34.6 (4): the first degeneracy inserts brackets at the inner layer. -/

end CategoryTheory.ModuleCat.FreeForgetResolution
