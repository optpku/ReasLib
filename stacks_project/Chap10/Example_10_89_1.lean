/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Example 10.89.1

@stack 059I

Tensor products need not commute with infinite products, even for the flat `ℤ`-module `ℚ`.
-/

open scoped TensorProduct
open TensorProduct

/-- The canonical `ℤ`-linear map from `ℚ` to
`ℚ ⊗[ℤ] (∏ n : ℕ+, ZMod n)` induced by the residue maps `ℤ → ZMod n`. -/
noncomputable def rat_to_tensor_pnat_zmod_product :
    ℚ →ₗ[ℤ] ℚ ⊗[ℤ] ((n : ℕ+) → ZMod n) :=
  (TensorProduct.comm ℤ ((n : ℕ+) → ZMod n) ℚ).toLinearMap.comp
    ((LinearMap.rTensor ℚ (Algebra.linearMap ℤ ((n : ℕ+) → ZMod n))).comp
      (TensorProduct.lid ℤ ℚ).symm.toLinearMap)

/-- A rational sequence has a common nonzero integer denominator when all its terms can be
written as `a n / m` for a single nonzero `m : ℤ`. -/
def has_common_integer_denominator (x : ℕ+ → ℚ) : Prop :=
  ∃ a : ℕ+ → ℤ, ∃ m : ℤ, m ≠ 0 ∧ ∀ n : ℕ+, x n = (a n : ℚ) / m

#check @TensorProduct.piRightHom
#check @TensorProduct.piScalarRightHom
