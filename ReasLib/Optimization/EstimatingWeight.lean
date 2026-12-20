/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Weights for estimating sequences

The weight starts at one and is multiplied by `1 - α k` at each step, where
`α k` is the interpolation coefficient. The finite product formula expresses
the weight after `k` steps in terms of the first `k` coefficients.
-/

public section

noncomputable section

namespace ReasLib.Optimization

/-- The estimating-sequence weight of interpolation coefficients `alpha` starts at one and
multiplies by `1 - alpha k` at step `k`. -/
@[expose] def estimatingWeight (alpha : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - alpha k) * estimatingWeight alpha k

/-- The recursively defined estimating-sequence weights are the finite products
`∏_{i=0}^{k-1} (1 - αᵢ)`. -/
-- Proof sketch: argue by induction on `k`. The base case is `k = 0`, where both sides equal `1`.
-- For the step, unfold `estimatingWeight` at `k + 1` and rewrite the finite product
-- over `Finset.range (k + 1)` as the last factor `(1 - α k)` times the product over
-- `Finset.range k`.
theorem estimatingWeight_eq_prod
    (α : ℕ → ℝ) (k : ℕ) :
    estimatingWeight α k =
      Finset.prod (Finset.range k) (fun i ↦ (1 - α i)) := by
  induction k with
  | zero =>
      -- At stage `0`, both the recursive owner and the empty product equal `1`.
      simp [estimatingWeight]
  | succ k hk =>
      -- Extend the product by its last factor and match the recursive definition of `λₖ₊₁`.
      rw [estimatingWeight, Finset.prod_range_succ_comm, hk]

end ReasLib.Optimization

end
