/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic complexity of the ellipsoid method

The complexity model assumes uniform bounds on the iteration count, the
oracle cost per iteration and the additional per-iteration overhead. For
accuracy `0 < ε < 1`, their respective orders are `n^2 log (1 / ε)`,
`m n`, and `n^2`.

Multiplying the iteration bound by the sum of the two per-iteration
cost bounds gives a uniform total-work bound of order
`n^3 (m + n) log (1 / ε)`.
-/

namespace EllipsoidMethod

/-- The ellipsoid method's iteration count, oracle arithmetic cost per iteration, and
additional per-iteration arithmetic overhead satisfy uniform pointwise bounds if there
are positive real constants bounding them by constant multiples of `n^2 log (1 / ε)`,
`m n`, and `n^2`, respectively. The iteration bound applies for every target accuracy
`ε ∈ (0, 1)` and positive dimension `n`. The oracle bound applies for positive `m` and
`n`, and the overhead bound applies for positive `n`. -/
@[expose] public def HasComplexityBounds
    (iterationCount : ℝ → ℕ → ℕ)
    (oracleCostPerIteration : ℕ → ℕ → ℕ)
    (extraCostPerIteration : ℕ → ℕ) : Prop :=
  ∃ C_it C_oracle C_iter : ℝ,
    0 < C_it ∧
      0 < C_oracle ∧
      0 < C_iter ∧
      (∀ {ε : ℝ} {n : ℕ}, ε ∈ Set.Ioo (0 : ℝ) 1 → 0 < n →
        (iterationCount ε n : ℝ) ≤ C_it * (n : ℝ) ^ 2 * Real.log (1 / ε)) ∧
      (∀ {m n : ℕ}, 0 < m → 0 < n →
        (oracleCostPerIteration m n : ℝ) ≤ C_oracle * (m : ℝ) * (n : ℝ)) ∧
      (∀ {n : ℕ}, 0 < n →
        (extraCostPerIteration n : ℝ) ≤ C_iter * (n : ℝ) ^ 2)

/-- The ellipsoid method has a uniform total arithmetic-work bound of
`O(n^3 (m + n) log (1 / ε))` if one positive constant bounds the iteration count times the
sum of the oracle cost and additional overhead per iteration by this rate at every accuracy
`ε ∈ (0, 1)` and all positive dimensions `m` and `n`. -/
@[expose] public def HasTotalArithmeticComplexityBound
    (iterationCount : ℝ → ℕ → ℕ)
    (oracleCostPerIteration : ℕ → ℕ → ℕ)
    (extraCostPerIteration : ℕ → ℕ) : Prop :=
  ∃ C : ℝ,
    0 < C ∧
      ∀ {ε : ℝ} {m n : ℕ},
        ε ∈ Set.Ioo (0 : ℝ) 1 →
        0 < m →
        0 < n →
        (iterationCount ε n * (oracleCostPerIteration m n + extraCostPerIteration n) : ℝ) ≤
          C * (n : ℝ) ^ 3 * ((m : ℝ) + (n : ℝ)) * Real.log (1 / ε)

-- Proof sketch: unfold `HasTotalArithmeticComplexityBound`; this is exactly the
-- explicit constant-factor form of the textbook total arithmetic estimate on the primitive
-- iteration-count and per-iteration arithmetic-work data.
/-- The ellipsoid method's total arithmetic-work bound is equivalent to the existence of
a positive constant satisfying the pointwise estimate for all admissible accuracies and
positive dimensions. -/
public theorem hasTotalArithmeticComplexityBound_iff
    (iterationCount : ℝ → ℕ → ℕ)
    (oracleCostPerIteration : ℕ → ℕ → ℕ)
    (extraCostPerIteration : ℕ → ℕ) :
    HasTotalArithmeticComplexityBound
        iterationCount oracleCostPerIteration extraCostPerIteration ↔
      ∃ C : ℝ,
        0 < C ∧
          ∀ {ε : ℝ} {m n : ℕ},
            ε ∈ Set.Ioo (0 : ℝ) 1 →
            0 < m →
            0 < n →
            (iterationCount ε n * (oracleCostPerIteration m n + extraCostPerIteration n) : ℝ) ≤
              C * (n : ℝ) ^ 3 * ((m : ℝ) + (n : ℝ)) * Real.log (1 / ε) := by
  rfl

/-- For an accuracy `ε ∈ (0, 1)`, the logarithm `log (1 / ε)` is nonnegative. -/
private lemma log_inv_nonneg_of_mem_Ioo_zero_one
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ Real.log (1 / ε) := by
  -- Proof comment: `0 < ε < 1` implies `1 < 1 / ε`, and the real logarithm is nonnegative on
  -- inputs at least `1`.
  have h_inv : 1 < 1 / ε := by
    simpa [one_div] using (one_lt_inv₀ hε.1).2 hε.2
  exact Real.log_nonneg h_inv.le

/-- The natural sum of the oracle cost and the additional overhead per iteration,
cast to `ℝ`, is bounded by the sum of the two component bounds. -/
private lemma combined_step_cost_le_component_sum
    {oracleCostPerIteration : ℕ → ℕ → ℕ}
    {extraCostPerIteration : ℕ → ℕ}
    {C_oracle C_iter : ℝ}
    (horacle_bound : ∀ {m n : ℕ}, 0 < m → 0 < n →
      (oracleCostPerIteration m n : ℝ) ≤ C_oracle * (m : ℝ) * (n : ℝ))
    (hextra_bound : ∀ {n : ℕ}, 0 < n →
      (extraCostPerIteration n : ℝ) ≤ C_iter * (n : ℝ) ^ 2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((oracleCostPerIteration m n + extraCostPerIteration n : ℕ) : ℝ) ≤
      C_oracle * (m : ℝ) * (n : ℝ) + C_iter * (n : ℝ) ^ 2 := by
  -- Proof comment: after rewriting the cast of the nat sum, the desired estimate is the direct
  -- sum of the two component bounds from the complexity model.
  rw [Nat.cast_add]
  exact add_le_add (horacle_bound hm hn) (hextra_bound hn)

/-- With nonnegative coefficients, the sum of the `m n` and `n^2` terms is bounded by
`n (m + n)` times the sum of their coefficients. -/
private lemma component_sum_le_scaled_dimension_sum
    {C_oracle C_iter : ℝ}
    (hC_oracle : 0 ≤ C_oracle)
    (hC_iter : 0 ≤ C_iter)
    (m n : ℕ) :
    C_oracle * (m : ℝ) * (n : ℝ) + C_iter * (n : ℝ) ^ 2 ≤
      (C_oracle + C_iter) * (n : ℝ) * ((m : ℝ) + (n : ℝ)) := by
  -- Proof comment: each summand is bounded by the same common factor `n * (m + n)`, since both
  -- `m` and `n` are at most `m + n` and the coefficients are nonnegative.
  have hm_nat : m ≤ m + n := by
    omega
  have hn_nat : n ≤ m + n := by
    omega
  have hm_le : (m : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
    exact_mod_cast hm_nat
  have hn_le : (n : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
    exact_mod_cast hn_nat
  have h_oracle_factor_nonneg : 0 ≤ C_oracle * (n : ℝ) := by
    positivity
  have h_oracle :
      C_oracle * (m : ℝ) * (n : ℝ) ≤
        C_oracle * (n : ℝ) * ((m : ℝ) + (n : ℝ)) := by
    have hmul :
        (C_oracle * (n : ℝ)) * (m : ℝ) ≤
          (C_oracle * (n : ℝ)) * ((m : ℝ) + (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hm_le h_oracle_factor_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have h_iter_factor_nonneg : 0 ≤ C_iter * (n : ℝ) := by
    positivity
  have h_iter :
      C_iter * (n : ℝ) ^ 2 ≤
        C_iter * (n : ℝ) * ((m : ℝ) + (n : ℝ)) := by
    have hmul :
        (C_iter * (n : ℝ)) * (n : ℝ) ≤
          (C_iter * (n : ℝ)) * ((m : ℝ) + (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hn_le h_iter_factor_nonneg
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
  calc
    C_oracle * (m : ℝ) * (n : ℝ) + C_iter * (n : ℝ) ^ 2
      ≤ C_oracle * (n : ℝ) * ((m : ℝ) + (n : ℝ)) +
          C_iter * (n : ℝ) * ((m : ℝ) + (n : ℝ)) := by
            exact add_le_add h_oracle h_iter
    _ = (C_oracle + C_iter) * (n : ℝ) * ((m : ℝ) + (n : ℝ)) := by
      ring

-- Proof sketch: unpack the constants from `EllipsoidMethod.HasComplexityBounds`, combine the
-- bounds `N_it = O(n^2 log (1 / ε))`, `C_oracle = O(m n)`, and `C_iter = O(n^2)` to obtain the
-- per-iteration estimate `O(m n + n^2) = O(n (m + n))`, and then multiply by the iteration-count
-- bound. The resulting total-complexity constant is still uniform in `ε ∈ (0, 1)`.
/-- Uniform bounds of order `n^2 log (1 / ε)` for the iteration count, `m n` for
the oracle cost per iteration, and `n^2` for the additional overhead per iteration imply
a uniform total arithmetic-work bound of order `n^3 (m + n) log (1 / ε)`. -/
public theorem totalArithmeticComplexity_bound
    (iterationCount : ℝ → ℕ → ℕ)
    (oracleCostPerIteration : ℕ → ℕ → ℕ)
    (extraCostPerIteration : ℕ → ℕ)
    (hmodel :
      EllipsoidMethod.HasComplexityBounds
        iterationCount oracleCostPerIteration extraCostPerIteration) :
    HasTotalArithmeticComplexityBound
      iterationCount oracleCostPerIteration extraCostPerIteration := by
  rcases hmodel with
    ⟨C_it, C_oracle, C_iter, hC_it, hC_oracle, hC_iter,
      hiter_bound, horacle_bound, hextra_bound⟩
  -- Proof comment: choose the product of the iteration-count constant and the compressed
  -- per-iteration constant as the final witness for the total arithmetic complexity.
  have hC :
      0 < C_it * (C_oracle + C_iter) := by
    positivity
  refine ⟨C_it * (C_oracle + C_iter), hC, ?_⟩
  intro ε m n hε hm hn
  -- Proof comment: the logarithm factor is nonnegative on the small-accuracy regime
  -- `ε ∈ (0, 1)`, so the iteration bound can be multiplied safely.
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) :=
    log_inv_nonneg_of_mem_Ioo_zero_one hε
  -- Proof comment: first combine the primitive oracle and overhead bounds, then compress the
  -- resulting `m n + n^2` expression into the canonical `n (m + n)` factor.
  have hstep_sum :
      ((oracleCostPerIteration m n + extraCostPerIteration n : ℕ) : ℝ) ≤
        C_oracle * (m : ℝ) * (n : ℝ) + C_iter * (n : ℝ) ^ 2 :=
    combined_step_cost_le_component_sum horacle_bound hextra_bound hm hn
  have hstep_bound :
      ((oracleCostPerIteration m n + extraCostPerIteration n : ℕ) : ℝ) ≤
        (C_oracle + C_iter) * (n : ℝ) * ((m : ℝ) + (n : ℝ)) := by
    exact hstep_sum.trans
      (component_sum_le_scaled_dimension_sum hC_oracle.le hC_iter.le m n)
  have hstep_bound_expanded :
      (oracleCostPerIteration m n : ℝ) + (extraCostPerIteration n : ℝ) ≤
        (C_oracle + C_iter) * (n : ℝ) * ((m : ℝ) + (n : ℝ)) := by
    simpa [Nat.cast_add] using hstep_bound
  have hstep_nonneg :
      0 ≤ (oracleCostPerIteration m n : ℝ) + (extraCostPerIteration n : ℝ) := by
    positivity
  have hiter_nonneg :
      0 ≤ C_it * (n : ℝ) ^ 2 * Real.log (1 / ε) :=
    mul_nonneg (by positivity) hlog_nonneg
  have hproduct :
      (iterationCount ε n : ℝ) *
          ((oracleCostPerIteration m n : ℝ) + (extraCostPerIteration n : ℝ)) ≤
        (C_it * (n : ℝ) ^ 2 * Real.log (1 / ε)) *
          ((C_oracle + C_iter) * (n : ℝ) * ((m : ℝ) + (n : ℝ))) := by
    exact mul_le_mul (hiter_bound hε hn) hstep_bound_expanded hstep_nonneg hiter_nonneg
  -- Proof comment: rewrite the nat-valued total work as a product of real casts, apply the two
  -- factor bounds, and normalize the polynomial expression into the textbook `n^3 (m + n)` form.
  calc
    (iterationCount ε n : ℝ) *
          ((oracleCostPerIteration m n : ℝ) + (extraCostPerIteration n : ℝ))
      ≤ (C_it * (n : ℝ) ^ 2 * Real.log (1 / ε)) *
          ((C_oracle + C_iter) * (n : ℝ) * ((m : ℝ) + (n : ℝ))) := hproduct
    _ = (C_it * (C_oracle + C_iter)) * (n : ℝ) ^ 3 *
          ((m : ℝ) + (n : ℝ)) * Real.log (1 / ε) := by
            ring

end EllipsoidMethod
