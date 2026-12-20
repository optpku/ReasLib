/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# Geometrically decaying sequences in ℓ²

For a vector `x` in a real normed space, `geometricTail α x` has entries
`α ^ (k + 1) • x`. If `0 ≤ α < 1`, the squared norms form a summable geometric
series of ratio `α ^ 2`, so the sequence belongs to ℓ².
-/

@[expose] public section

open scoped ENNReal

namespace ReasLib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The geometrically discounted contribution of an arbitrary initial value. -/
def geometricTail (α : ℝ) (x : E) (k : ℕ) : E := α ^ (k + 1) • x

/-- The geometric tail of any vector is square summable when `0 ≤ α < 1`. -/
theorem geometricTail_memℓp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x : E) :
    Memℓp (geometricTail α x) 2 := by
  apply memℓp_gen
  have hα2 : α ^ 2 < 1 := pow_lt_one₀ hα0 hα1 (by decide)
  have h := (summable_geometric_of_lt_one (sq_nonneg α) hα2).mul_left
    (α ^ 2 * ‖x‖ ^ 2)
  have hterms : (fun k : ℕ ↦ ‖geometricTail α x k‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun k : ℕ ↦ (α ^ 2 * ‖x‖ ^ 2) * (α ^ 2) ^ k) := by
    funext k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, geometricTail, norm_smul,
      Real.norm_eq_abs, abs_pow, abs_of_nonneg hα0]
    have hpow : (α ^ k) ^ 2 = (α ^ 2) ^ k := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    simp only [pow_succ α k, mul_pow, hpow]
    ring
  rw [hterms]
  exact h

end ReasLib
