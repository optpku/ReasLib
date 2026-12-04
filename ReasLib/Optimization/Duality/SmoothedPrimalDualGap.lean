module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.PNat.Basic
public import ReasLib.Optimization.Duality.PrimalDualGap
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothed primal-dual gaps with linear averaging

The dual average uses weights proportional to `i + 1`. A smoothing parameter
balances the direct approximation bias against the residual term that is
inversely proportional to the parameter. With the assumed smoothed residual
bound, the unsmoothed gap is nonnegative and bounded by a term of order
`1 / N` plus a smooth-model term of order `1 / N²`. The module also gives
iteration bounds for a prescribed gap tolerance.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), as credited at the ReasBook project level.
-/

noncomputable section

open scoped BigOperators

/-- The sum of the real numbers `1, …, N + 1` is `(N + 1) (N + 2) / 2`. -/
public lemma sum_range_add_one_cast (N : ℕ) :
    Finset.sum (Finset.range (N + 1)) (fun i => ((i : ℝ) + 1)) =
      ((N : ℝ) + 1) * ((N : ℝ) + 2) / 2 := by
  classical
  have hNat :
      (Finset.sum (Finset.range (N + 1)) (fun i => i)) * 2 = (N + 1) * N := by
    simpa using (Finset.sum_range_id_mul_two (N + 1))
  have hCast := congrArg (fun t : ℕ => (t : ℝ)) hNat
  have hsum_i :
      Finset.sum (Finset.range (N + 1)) (fun i => (i : ℝ)) =
        ((N : ℝ) + 1) * (N : ℝ) / 2 := by
    refine (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2 ?_
    have :
        Finset.sum (Finset.range (N + 1)) (fun i => (i : ℝ)) * 2 =
          ((N : ℝ) + 1) * (N : ℝ) := by
      simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_assoc, add_comm,
        add_left_comm, mul_assoc, mul_comm, mul_left_comm] using hCast
    simpa [mul_assoc] using this
  calc
    Finset.sum (Finset.range (N + 1)) (fun i => ((i : ℝ) + 1)) =
        Finset.sum (Finset.range (N + 1)) (fun i => (i : ℝ)) +
          Finset.sum (Finset.range (N + 1)) (fun _ => (1 : ℝ)) := by
        simpa using
          (Finset.sum_add_distrib (s := Finset.range (N + 1))
            (f := fun i => (i : ℝ)) (g := fun _ => (1 : ℝ)))
    _ = ((N : ℝ) + 1) * (N : ℝ) / 2 + ((N : ℝ) + 1) := by
        simp [hsum_i]
    _ = ((N : ℝ) + 1) * ((N : ℝ) + 2) / 2 := by ring

namespace ReasLib.Optimization.Duality

universe u v

variable {E₁ : Type u} {E₂ : Type v}

/-- The linearly increasing weight with normalization for the prefix of length `N + 1`,
defined for every natural index `i`. -/
@[expose] public def linearAverageWeight (N i : ℕ) : ℝ :=
  2 * ((i : ℝ) + 1) / (((N : ℝ) + 1) * ((N : ℝ) + 2))

/-- The linear averaging weight is nonnegative at every natural index. -/
public theorem linearAverageWeight_nonneg (N i : ℕ) : 0 ≤ linearAverageWeight N i := by
  unfold linearAverageWeight
  positivity

/-- The increasing weights on `Fin (N + 1)` are `2 (i + 1) / ((N + 1) (N + 2))`. -/
@[expose] public def linearAverageWeights (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ linearAverageWeight N i

/-- At index `i`, the linear averaging weight is `2 (i + 1) / ((N + 1) (N + 2))`. -/
public theorem linearAverageWeights_apply (N : ℕ) (i : Fin (N + 1)) :
    linearAverageWeights N i =
      (2 * (((i : ℕ) : ℝ) + 1)) / (((N : ℝ) + 1) * ((N : ℝ) + 2)) :=
  rfl

/-- The linear averaging weights sum to one. -/
public theorem sum_linearAverageWeights (N : ℕ) :
    ∑ i, linearAverageWeights N i = 1 := by
  let den : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2)
  have hden : den ≠ 0 := by
    dsimp [den]
    positivity
  -- Rewrite the `Fin`-indexed weights as an arithmetic progression over `range`.
  change ∑ i : Fin (N + 1), (2 * (((i : ℕ) : ℝ) + 1)) / den = 1
  have hsum := sum_range_add_one_cast N
  -- Pull out the common denominator and simplify the arithmetic-series value.
  calc
    (∑ i : Fin (N + 1), (2 * (((i : ℕ) : ℝ) + 1)) / den)
        = Finset.sum (Finset.range (N + 1))
            (fun i : ℕ ↦ (2 * ((i : ℝ) + 1)) / den) := by
              simpa using (Fin.sum_univ_eq_sum_range
                (fun i : ℕ ↦ (2 * ((i : ℝ) + 1)) / den) (N + 1))
    _ = Finset.sum (Finset.range (N + 1))
            (fun i ↦ (2 / den) * ((((i : ℕ) : ℝ) + 1))) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                rw [div_eq_mul_inv, div_eq_mul_inv]
                ring
    _ = (2 / den) *
          Finset.sum (Finset.range (N + 1)) (fun i ↦ ((((i : ℕ) : ℝ) + 1))) := by
            rw [Finset.mul_sum]
    _ = (2 / den) *
          ((((N : ℝ) + 1) * ((N : ℝ) + 2)) / 2) := by
            rw [hsum]
    _ = 1 := by
          dsimp [den] at hden ⊢
          field_simp [hden]

/-- The linear averaging weights on the natural indices `0, …, N` sum to one. -/
public theorem sum_range_linearAverageWeight (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), linearAverageWeight N i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_linearAverageWeights N

/-- The center of mass with linear averaging weights is the finite sum of the points
scaled by `2 (i + 1) / ((N + 1) (N + 2))`. -/
public theorem centerMass_linearAverageWeights_eq_sum
    [AddCommGroup E₂] [Module ℝ E₂]
    (N : ℕ) (u : Fin (N + 1) → E₂) :
    Finset.univ.centerMass (linearAverageWeights N) u =
      ∑ i, linearAverageWeights N i • u i := by
  simpa using
    (Finset.univ.centerMass_eq_of_sum_1 u (sum_linearAverageWeights N))

section BalancedSmoothing

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- For an operator `A` into the strong dual, budgets `D₁, D₂`, and a positive iteration
count `N`, the smoothing parameter is `2 ‖A‖ / √(N (N + 1)) * √(D₁ / D₂)`. -/
@[expose] public def balancedSmoothingParameter
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+) : ℝ :=
  (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ / D₂)

/-- The balanced smoothing parameter evaluates to `2 ‖A‖ / √(N (N + 1)) * √(D₁ / D₂)`
for real budgets `D₁, D₂` and a positive iteration count `N`. -/
public theorem balancedSmoothingParameter_eq
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+) :
    balancedSmoothingParameter A D₁ D₂ N =
      (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ / D₂) :=
  rfl

/-- If `0 ≤ D₁`, multiplying the balanced smoothing parameter by `D₂` gives the bias
`2 ‖A‖ √(D₁ D₂) / √(N (N + 1))`. -/
public lemma balancedSmoothingParameter_mul_eq
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+)
    (hD₁ : 0 ≤ D₁) :
    balancedSmoothingParameter A D₁ D₂ N * D₂ =
      (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) := by
  -- Expand `μ(N)` and isolate the scalar identity in `D₁` and `D₂`.
  rw [balancedSmoothingParameter_eq]
  calc
    ((2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ / D₂)) * D₂
        = (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) *
            (Real.sqrt (D₁ / D₂) * D₂) := by
              ring
    _ = (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) *
          ((Real.sqrt D₁ / Real.sqrt D₂) * D₂) := by
            rw [Real.sqrt_div hD₁ D₂]
    _ = (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) *
          (Real.sqrt D₁ * (D₂ / Real.sqrt D₂)) := by
            ring
    _ = (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) *
          (Real.sqrt D₁ * Real.sqrt D₂) := by
            rw [Real.div_sqrt]
    _ = (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) := by
            rw [← Real.sqrt_mul hD₁ D₂]

/-- For `0 ≤ D₁` and `0 < D₂`, the square of the balanced smoothing parameter is
`4 ‖A‖² D₁ / (D₂ N (N + 1))`. -/
public lemma balancedSmoothingParameter_sq_eq
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂) :
    balancedSmoothingParameter A D₁ D₂ N ^ 2 =
      (4 * ‖A‖ ^ (2 : ℕ) * D₁) / (D₂ * ((N : ℝ) * ((N : ℝ) + 1))) := by
  let n : ℝ := (N : ℝ) * ((N : ℝ) + 1)
  have hn : 0 ≤ n := by
    dsimp [n]
    positivity
  have hn_pos : 0 < n := by
    dsimp [n]
    positivity
  have hratio : 0 ≤ D₁ / D₂ := by
    exact div_nonneg hD₁ hD₂.le
  -- Square the explicit formula and collapse both square roots using nonnegativity.
  rw [balancedSmoothingParameter_eq]
  calc
    ((2 * ‖A‖ / Real.sqrt n) * Real.sqrt (D₁ / D₂)) ^ 2
        = (2 * ‖A‖ / Real.sqrt n) ^ 2 * (Real.sqrt (D₁ / D₂)) ^ 2 := by
              ring
    _ = (2 * ‖A‖ / Real.sqrt n) ^ 2 * (D₁ / D₂) := by
          rw [Real.sq_sqrt hratio]
    _ = (((2 * ‖A‖) ^ 2) / (Real.sqrt n) ^ 2) * (D₁ / D₂) := by
          ring
    _ = (((2 * ‖A‖) ^ 2) / n) * (D₁ / D₂) := by
          rw [Real.sq_sqrt hn]
    _ = (4 * ‖A‖ ^ (2 : ℕ) * D₁) / (D₂ * n) := by
          have hn_ne : n ≠ 0 := by positivity
          have hD₂_ne : D₂ ≠ 0 := by linarith
          field_simp [hn_ne, hD₂_ne]
          ring
    _ = (4 * ‖A‖ ^ (2 : ℕ) * D₁) / (D₂ * ((N : ℝ) * ((N : ℝ) + 1))) := by
          rfl

/-- For `0 ≤ D₁` and `0 < D₂`, the reciprocal term
`4 ‖A‖² D₁ / (μ(N) N (N + 1))` equals the direct bias `μ(N) D₂`, including at `μ(N) = 0`. -/
public lemma reciprocal_gap_term_eq_balanced_bias
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂) :
    (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
        (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) =
      balancedSmoothingParameter A D₁ D₂ N * D₂ := by
  let μ := balancedSmoothingParameter A D₁ D₂ N
  let n : ℝ := (N : ℝ) * ((N : ℝ) + 1)
  have hn_pos : 0 < n := by
    dsimp [n]
    positivity
  have hD₂n_ne : D₂ * n ≠ 0 := by
    positivity
  have hμsq :
      μ ^ 2 = (4 * ‖A‖ ^ (2 : ℕ) * D₁) / (D₂ * n) := by
    simpa [μ, n] using balancedSmoothingParameter_sq_eq A D₁ D₂ N hD₁ hD₂
  have hnum :
      4 * ‖A‖ ^ (2 : ℕ) * D₁ = μ ^ 2 * (D₂ * n) := by
    exact (div_eq_iff hD₂n_ne).mp hμsq.symm
  -- Substitute the balanced numerator and cancel the common `μ * n` factor.
  rw [hnum]
  by_cases hμ : μ = 0
  · simp [hμ, μ, n]
  · have hn_ne : n ≠ 0 := by positivity
    -- Cross-multiply by the nonzero denominator instead of asking `field_simp` to guess
    -- the intended cancellation pattern.
    apply (div_eq_iff (mul_ne_zero hμ hn_ne)).2
    ring

/-- For `0 ≤ D₁` and `0 < D₂`, the direct smoothing bias and reciprocal term combine into
`4 ‖A‖ √(D₁ D₂) / √(N (N + 1))` in the gap endpoint, with the model term
`4 M D₁ / (N (N + 1))` carried through. -/
public lemma balanced_smoothing_gap_endpoint_eq
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ M : ℝ) (N : ℕ+)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂) :
    balancedSmoothingParameter A D₁ D₂ N * D₂ +
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1)) =
      ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))) := by
  have hfirst := balancedSmoothingParameter_mul_eq A D₁ D₂ N hD₁
  have hsecond := reciprocal_gap_term_eq_balanced_bias A D₁ D₂ N hD₁ hD₂
  -- Replace both smoothing contributions by the same canonical half-term.
  rw [hsecond, hfirst]
  ring

/-- Let `û_N` be the center of mass with linear averaging weights and `μ(N)` the balanced
smoothing parameter. If `φ(û_N) ≤ fμ x_N ≤ f x_N`, the smoothing error at `x_N` is at most
`μ(N) D₂`, and the residual gap is at most
`4 ‖A‖² D₁ / (μ(N) N (N + 1)) + 4 M D₁ / (N (N + 1))`, then the primal-dual gap lies in
the closed interval from zero to the sum of the bias and the residual bound. -/
public theorem gap_mem_Icc_of_balanced_smoothed_residual
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (f fμ : E₁ → ℝ) (φ : E₂ → ℝ)
    (N : ℕ+) (xN : E₁) (u : Fin ((N : ℕ) + 1) → E₂)
    (D₁ D₂ M : ℝ)
    (hxN_approx :
      fμ xN ≥ f xN - balancedSmoothingParameter A D₁ D₂ N * D₂)
    (hφ_le : φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ fμ xN)
    (hfμ_le : fμ xN ≤ f xN)
    (hsmoothed_gap :
      fμ xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
          (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))) :
    f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ∈ Set.Icc 0
      (balancedSmoothingParameter A D₁ D₂ N * D₂ +
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))) := by
  -- Repackage the explicit-model hypotheses into the pointwise lower-approximation gap theorem.
  rcases Set.mem_Icc.mp
      (ReasLib.Optimization.Duality.gap_mem_Icc_of_smoothed_lower_approximation
      (f := f) (fμ₂ := fμ) (φ := φ)
      (μ₂ := balancedSmoothingParameter A D₁ D₂ N) (D₂ := D₂)
      (r :=
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
          (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1)))
      (xBar := xN)
      (uBar := Finset.univ.centerMass (linearAverageWeights N) u)
      hxN_approx hφ_le hsmoothed_gap hfμ_le) with ⟨hlow, hup⟩
  refine Set.mem_Icc.mpr ⟨hlow, ?_⟩
  -- Only reassociation separates the imported endpoint from the displayed one.
  simpa [add_assoc] using hup

/-- Use the balanced parameter `μ(N)` and the center of mass `û_N` with linear averaging
weights. Suppose `0 ≤ D₁`, `0 < D₂`, `φ(û_N) ≤ fμ x_N ≤ f x_N`, the smoothing error at
`x_N` is at most `μ(N) D₂`, and the residual gap is at most
`4 ‖A‖² D₁ / (μ(N) N (N + 1)) + 4 M D₁ / (N (N + 1))`. Then the primal-dual gap lies in
the closed interval from zero to `4 ‖A‖ √(D₁ D₂) / √(N (N + 1)) + 4 M D₁ / (N (N + 1))`. -/
public theorem gap_mem_Icc_of_balanced_smoothing
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (f fμ : E₁ → ℝ) (φ : E₂ → ℝ)
    (N : ℕ+) (xN : E₁) (u : Fin ((N : ℕ) + 1) → E₂)
    (D₁ D₂ M : ℝ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂)
    (hxN_approx :
      fμ xN ≥ f xN - balancedSmoothingParameter A D₁ D₂ N * D₂)
    (hφ_le : φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ fμ xN)
    (hfμ_le : fμ xN ≤ f xN)
    (hsmoothed_gap :
      fμ xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
          (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))) :
    f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ∈ Set.Icc 0
      ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))) := by
  have hgap :=
    gap_mem_Icc_of_balanced_smoothed_residual
      A f fμ φ N xN u D₁ D₂ M hxN_approx hφ_le hfμ_le hsmoothed_gap
  -- Rewrite the raw upper endpoint using the optimized choice of `μ(N)`.
  simpa [balanced_smoothing_gap_endpoint_eq A D₁ D₂ M N hD₁ hD₂] using hgap

/-- Let `μ(N)` be the balanced smoothing parameter and `û_N` the center of mass with
linear averaging weights. Suppose `0 ≤ D₁`, `0 < D₂`, `φ(û_N) ≤ fμ x_N ≤ f x_N`, the
smoothing error at `x_N` is at most `μ(N) D₂`, and the smoothed residual is at most
`4 ‖A‖² D₁ / (μ(N) N (N + 1))`. For `ε > 0`, if
`4 ‖A‖ √(D₁ D₂) / ε ≤ √(N (N + 1))`, then the primal-dual gap
`f x_N - φ(û_N)` is at most `ε`. -/
public theorem gap_le_of_zero_model_smoothing
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (f fμ : E₁ → ℝ) (φ : E₂ → ℝ)
    (N : ℕ+) (xN : E₁) (u : Fin ((N : ℕ) + 1) → E₂)
    (D₁ D₂ ε : ℝ) (hε : 0 < ε) (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂)
    (hxN_approx :
      fμ xN ≥ f xN - balancedSmoothingParameter A D₁ D₂ N * D₂)
    (hφ_le : φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ fμ xN)
    (hfμ_le : fμ xN ≤ f xN)
    (hsmoothed_gap :
      fμ xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
          (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))))
    (hiter :
      (4 * ‖A‖ * Real.sqrt (D₁ * D₂)) / ε ≤
        Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) :
    f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ ε := by
  have hgap :=
    gap_mem_Icc_of_balanced_smoothing
      A f fμ φ N xN u D₁ D₂ 0 hD₁ hD₂ hxN_approx hφ_le hfμ_le (by
        simpa using hsmoothed_gap)
  have hupper :
      f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤
        (4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) := by
    simpa using hgap.2
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := by
    positivity
  have hiter' :
      4 * ‖A‖ * Real.sqrt (D₁ * D₂) ≤
        ε * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := by
    have hiter'' := (div_le_iff₀ hε).mp hiter
    simpa [mul_comm] using hiter''
  have hε_bound :
      (4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) ≤ ε := by
    have :
        (4 * ‖A‖ * Real.sqrt (D₁ * D₂)) /
            Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) ≤ ε :=
      (div_le_iff₀ hsqrt_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hiter')
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  exact le_trans hupper hε_bound

/-- For `ε > 0`, the balanced gap endpoint is at most `ε` if the iteration count `N` is at
least `4 ‖A‖ √(D₁ D₂) / ε + 2 √(M D₁ / ε)`. The model contribution `M D₁` can have
either sign. -/
public lemma smoothing_gap_endpoint_le_of_iteration_bound
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    (N : ℕ+) (D₁ D₂ M ε : ℝ) (hε : 0 < ε)
    (hiter :
      (4 * ‖A‖ * Real.sqrt (D₁ * D₂)) / ε + 2 * Real.sqrt (M * D₁ / ε) ≤ (N : ℝ)) :
    ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
      (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))) ≤ ε := by
  let a : ℝ := 4 * ‖A‖ * Real.sqrt (D₁ * D₂)
  let s : ℝ := Real.sqrt (M * D₁ / ε)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]
    positivity
  have hn_pos : 0 < (N : ℝ) := by
    exact_mod_cast N.pos
  have hn_ne : (N : ℝ) ≠ 0 := by
    linarith
  have hsqrt_ge : (N : ℝ) ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) := by
    refine (Real.le_sqrt' hn_pos).2 ?_
    nlinarith
  have hfirst_term :
      (4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) ≤
        a / (N : ℝ) := by
    have hdiv :
        a / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) ≤ a / (N : ℝ) := by
      exact div_le_div_of_nonneg_left ha_nonneg hn_pos hsqrt_ge
    simpa [a, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hs_sq :
      s ^ 2 = max (M * D₁ / ε) 0 := by
    dsimp [s]
    simpa using (Real.sq_sqrt' : Real.sqrt (M * D₁ / ε) ^ 2 = max (M * D₁ / ε) 0)
  have hratio_le : M * D₁ / ε ≤ s ^ 2 := by
    rw [hs_sq]
    exact le_max_left _ _
  have hMD₁_le : M * D₁ ≤ ε * s ^ 2 := by
    have hmul : M * D₁ ≤ s ^ 2 * ε := by
      exact (div_le_iff₀ hε).1 hratio_le
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hsecond_term :
      (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1)) ≤ (4 * ε * s ^ 2) / ((N : ℝ) ^ 2) := by
    have hstep1 :
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1)) ≤
          (4 * ε * s ^ 2) / ((N : ℝ) * ((N : ℝ) + 1)) := by
      have hnum_le : 4 * M * D₁ ≤ 4 * ε * s ^ 2 := by
        nlinarith
      exact div_le_div_of_nonneg_right hnum_le (by positivity)
    have hstep2 :
        (4 * ε * s ^ 2) / ((N : ℝ) * ((N : ℝ) + 1)) ≤
          (4 * ε * s ^ 2) / ((N : ℝ) ^ 2) := by
      have hnum_nonneg : 0 ≤ 4 * ε * s ^ 2 := by
        positivity
      have hn_sq_pos : 0 < (N : ℝ) ^ 2 := by
        positivity
      have hn_sq_le : (N : ℝ) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + 1) := by
        nlinarith
      exact div_le_div_of_nonneg_left hnum_nonneg hn_sq_pos hn_sq_le
    exact le_trans hstep1 hstep2
  have hdiv_nonneg : 0 ≤ a / ε := by
    exact div_nonneg ha_nonneg hε.le
  have htwo_s_le : 2 * s ≤ (N : ℝ) := by
    linarith
  let y : ℝ := (2 * s) / (N : ℝ)
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (by positivity) hn_pos.le
  have hy_le_one : y ≤ 1 := by
    dsimp [y]
    rw [div_le_iff₀ hn_pos]
    linarith
  have hy_rewrite : ((N : ℝ) - 2 * s) / (N : ℝ) = 1 - y := by
    dsimp [y]
    field_simp [hn_ne]
  have hfirst_budget : a / (N : ℝ) ≤ ε * (1 - y) := by
    have hbudget : a / ε ≤ (N : ℝ) - 2 * s := by
      linarith
    have hbudget_div : (a / ε) / (N : ℝ) ≤ ((N : ℝ) - 2 * s) / (N : ℝ) := by
      exact div_le_div_of_nonneg_right hbudget hn_pos.le
    have ha_rewrite : a / (N : ℝ) = ε * ((a / ε) / (N : ℝ)) := by
      field_simp [hε.ne', hn_ne]
    calc
      a / (N : ℝ) = ε * ((a / ε) / (N : ℝ)) := ha_rewrite
      _ ≤ ε * (((N : ℝ) - 2 * s) / (N : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hbudget_div hε.le
      _ = ε * (1 - y) := by rw [hy_rewrite]
  have hsecond_budget : (4 * ε * s ^ 2) / ((N : ℝ) ^ 2) = ε * y ^ 2 := by
    dsimp [y]
    field_simp [hn_ne]
    ring
  have hcombined :
      a / (N : ℝ) + (4 * ε * s ^ 2) / ((N : ℝ) ^ 2) ≤ ε := by
    calc
      a / (N : ℝ) + (4 * ε * s ^ 2) / ((N : ℝ) ^ 2)
          ≤ ε * (1 - y) + ε * y ^ 2 := by
              rw [hsecond_budget]
              exact add_le_add hfirst_budget le_rfl
      _ = ε * ((1 - y) + y ^ 2) := by ring
      _ ≤ ε * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            nlinarith [hy_nonneg, hy_le_one]
      _ = ε := by ring
  -- Bound the displayed endpoint by the simpler quadratic expression controlled by `hiter`.
  calc
    ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1)))
        ≤ a / (N : ℝ) + (4 * ε * s ^ 2) / ((N : ℝ) ^ 2) := by
              exact add_le_add hfirst_term hsecond_term
    _ ≤ ε := hcombined

/-- Suppose the gap between `xN` and the linearly weighted dual average is in the balanced
smoothing interval. For `ε > 0`, if the iteration count is at least
`4 ‖A‖ √(D₁ D₂) / ε + 2 √(M D₁ / ε)`, the gap is at most `ε`. -/
public theorem gap_le_of_iteration_bound
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (f : E₁ → ℝ) (φ : E₂ → ℝ)
    (N : ℕ+) (xN : E₁) (u : Fin ((N : ℕ) + 1) → E₂)
    (D₁ D₂ M ε : ℝ) (hε : 0 < ε)
    (hgap :
      f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ∈ Set.Icc 0
        ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
          (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))))
    (hiter :
      (4 * ‖A‖ * Real.sqrt (D₁ * D₂)) / ε + 2 * Real.sqrt (M * D₁ / ε) ≤ (N : ℝ)) :
    f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ ε := by
  -- Extract the interval upper bound and compare it with the iteration-count estimate.
  exact le_trans hgap.2 <|
    smoothing_gap_endpoint_le_of_iteration_bound A N D₁ D₂ M ε hε hiter

end BalancedSmoothing

/-- At the linear smoothing parameter, multiplying `μ²` by the budget, convexity
parameters, and squared iteration factor gives `4 Aop² D1` when `D2 ≠ 0`. -/
public theorem linearSmoothingParameter_sq_mul (D1 D2 σ1 σ2 μ Aop : ℝ) (N : ℕ)
    (hμ_def : μ = (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 / (σ1 * σ2 * D2)))
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hD2ne : D2 ≠ 0) :
    μ ^ 2 * (σ1 * σ2 * D2) * ((N : ℝ) + 1) ^ 2 = 4 * Aop ^ 2 * D1 := by
  have hdenom_nonneg : 0 ≤ σ1 * σ2 * D2 := by
    have hσ1_nonneg : 0 ≤ σ1 := le_of_lt hσ1
    have hσ2_nonneg : 0 ≤ σ2 := le_of_lt hσ2
    have hσ12_nonneg : 0 ≤ σ1 * σ2 := mul_nonneg hσ1_nonneg hσ2_nonneg
    exact mul_nonneg hσ12_nonneg hD2
  have hnonneg : 0 ≤ D1 / (σ1 * σ2 * D2) := by
    exact div_nonneg hD1 hdenom_nonneg
  have hμ_sq : μ ^ 2 = (2 * Aop / ((N : ℝ) + 1)) ^ 2 * (D1 / (σ1 * σ2 * D2)) := by
    calc
      μ ^ 2 = ((2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 / (σ1 * σ2 * D2))) ^ 2 := by
        simp [hμ_def]
      _ = (2 * Aop / ((N : ℝ) + 1)) ^ 2 * (Real.sqrt (D1 / (σ1 * σ2 * D2))) ^ 2 := by
        ring
      _ = (2 * Aop / ((N : ℝ) + 1)) ^ 2 * (D1 / (σ1 * σ2 * D2)) := by
        simp [Real.sq_sqrt hnonneg]
  have hσ1ne : σ1 ≠ 0 := ne_of_gt hσ1
  have hσ2ne : σ2 ≠ 0 := ne_of_gt hσ2
  have hN1ne : ((N : ℝ) + 1) ≠ 0 := by nlinarith
  field_simp [hσ1ne, hσ2ne, hD2ne, hN1ne] at hμ_sq
  nlinarith [hμ_sq]

/-- For a nonnegative dual budget `D2` and positive convexity parameters, the linear
smoothing bias `μ * D2` is `2 Aop / (N + 1)` times `√(D1 * D2 / (σ1 * σ2))`. -/
public theorem linearSmoothingParameter_mul_budget (D1 D2 σ1 σ2 μ Aop : ℝ) (N : ℕ)
    (hμ_def : μ = (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 / (σ1 * σ2 * D2)))
    (hD2 : 0 ≤ D2) (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) :
    μ * D2 = (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
  by_cases hD2zero : D2 = 0
  · simp [hμ_def, hD2zero]
  · have hσ1ne : σ1 ≠ 0 := ne_of_gt hσ1
    have hσ2ne : σ2 ≠ 0 := ne_of_gt hσ2
    have hD2ne : D2 ≠ 0 := hD2zero
    have hsqrt : Real.sqrt (D2 * D2) = D2 := by
      simpa using (Real.sqrt_mul_self hD2)
    have hmul : D1 / (σ1 * σ2 * D2) * (D2 * D2) = D1 * D2 / (σ1 * σ2) := by
      field_simp [hD2ne, hσ1ne, hσ2ne]
    have hmul_sqrt :
        Real.sqrt (D1 / (σ1 * σ2 * D2)) * Real.sqrt (D2 * D2) =
          Real.sqrt (D1 / (σ1 * σ2 * D2) * (D2 * D2)) := by
      have hnonneg : 0 ≤ D2 * D2 := mul_nonneg hD2 hD2
      exact (Real.sqrt_mul' (D1 / (σ1 * σ2 * D2)) hnonneg).symm
    have hcalc :
        Real.sqrt (D1 / (σ1 * σ2 * D2)) * D2 =
          Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
      calc
        Real.sqrt (D1 / (σ1 * σ2 * D2)) * D2
            = Real.sqrt (D1 / (σ1 * σ2 * D2)) * Real.sqrt (D2 * D2) := by
                simp [hsqrt]
        _ = Real.sqrt (D1 / (σ1 * σ2 * D2) * (D2 * D2)) := by
                simpa using hmul_sqrt
        _ = Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
                simp [hmul]
    calc
      μ * D2 = (2 * Aop / ((N : ℝ) + 1)) * (Real.sqrt (D1 / (σ1 * σ2 * D2)) * D2) := by
        rw [hμ_def, mul_assoc]
      _ = (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
        simp [hcalc]

/-- The inverse-`μ` term equals `μ * D2` scaled by `(N+1)/(N+2)`. -/
public theorem reciprocal_linearSmoothing_eq (D1 D2 σ1 σ2 μ Aop : ℝ) (N : ℕ)
    (hμ_def : μ = (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 / (σ1 * σ2 * D2)))
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hμ : μ ≠ 0) :
    (4 * (1 / (μ * σ2)) * Aop ^ 2 * D1) /
        (σ1 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) =
      μ * D2 * ((N : ℝ) + 1) / ((N : ℝ) + 2) := by
  have hD2ne : D2 ≠ 0 := by
    intro hD2zero
    apply hμ
    simp [hμ_def, hD2zero]
  have hμ_sq' := linearSmoothingParameter_sq_mul (D1 := D1) (D2 := D2) (σ1 := σ1) (σ2 := σ2) (μ := μ)
    (Aop := Aop) (N := N) hμ_def hσ1 hσ2 hD1 hD2 hD2ne
  have hσ1ne : σ1 ≠ 0 := ne_of_gt hσ1
  have hσ2ne : σ2 ≠ 0 := ne_of_gt hσ2
  have hN1ne : ((N : ℝ) + 1) ≠ 0 := by nlinarith
  have hN2ne : ((N : ℝ) + 2) ≠ 0 := by nlinarith
  field_simp [hμ, hσ1ne, hσ2ne, hN1ne, hN2ne]
  convert hμ_sq'.symm using 1
  ring

/-- For nonnegative budgets and coupling norm, the reciprocal term at the linear
smoothing parameter is at most the direct smoothing bias, including when `μ = 0`. -/
public theorem reciprocal_linearSmoothing_le (D1 D2 σ1 σ2 μ Aop : ℝ) (N : ℕ)
    (hμ_def : μ = (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 / (σ1 * σ2 * D2)))
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hAop : 0 ≤ Aop) :
    (4 * (1 / (μ * σ2)) * Aop ^ 2 * D1) /
        (σ1 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤
      (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
  by_cases hμ : μ = 0
  · have hNpos : 0 < (N : ℝ) + 1 := by nlinarith
    have hfrac_nonneg : 0 ≤ (2 * Aop) / ((N : ℝ) + 1) := by
      exact div_nonneg (by nlinarith [hAop]) (le_of_lt hNpos)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
      exact Real.sqrt_nonneg _
    have hRHS_nonneg : 0 ≤ (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
      exact mul_nonneg hfrac_nonneg hsqrt_nonneg
    simpa [hμ] using hRHS_nonneg
  · have hμterm_eq :=
        reciprocal_linearSmoothing_eq (D1 := D1) (D2 := D2) (σ1 := σ1) (σ2 := σ2) (μ := μ) (Aop := Aop)
          (N := N) hμ_def hσ1 hσ2 hD1 hD2 hμ
    have hratio_le : ((N : ℝ) + 1) / ((N : ℝ) + 2) ≤ (1 : ℝ) := by
      have hN2pos : 0 < (N : ℝ) + 2 := by nlinarith
      exact (div_le_one hN2pos).2 (by nlinarith)
    have hμ_nonneg : 0 ≤ μ := by
      have hNpos : 0 < (N : ℝ) + 1 := by nlinarith
      have hsqrt_nonneg : 0 ≤ Real.sqrt (D1 / (σ1 * σ2 * D2)) := by
        exact Real.sqrt_nonneg _
      have hfrac_nonneg : 0 ≤ (2 * Aop) / ((N : ℝ) + 1) := by
        exact div_nonneg (by nlinarith [hAop]) (le_of_lt hNpos)
      simpa [hμ_def] using mul_nonneg hfrac_nonneg hsqrt_nonneg
    have hμD2_nonneg : 0 ≤ μ * D2 := by
      exact mul_nonneg hμ_nonneg hD2
    have hscale_le : μ * D2 * (((N : ℝ) + 1) / ((N : ℝ) + 2)) ≤ μ * D2 := by
      have hle := mul_le_mul_of_nonneg_left hratio_le hμD2_nonneg
      simpa [mul_assoc] using hle
    have hμD2 :=
      linearSmoothingParameter_mul_budget (D1 := D1) (D2 := D2) (σ1 := σ1) (σ2 := σ2) (μ := μ) (Aop := Aop)
        (N := N) hμ_def hD2 hσ1 hσ2
    calc
      (4 * (1 / (μ * σ2)) * Aop ^ 2 * D1) /
          (σ1 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) =
          μ * D2 * (((N : ℝ) + 1) / ((N : ℝ) + 2)) := by
            simpa [div_eq_mul_inv, mul_assoc] using hμterm_eq
      _ ≤ μ * D2 := hscale_le
      _ = (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
            simpa using hμD2

/-- At the linear smoothing parameter, the sum of the direct bias and reciprocal term
is bounded by `4 Aop / (N + 1)` times `√(D1 * D2 / (σ1 * σ2))`. -/
public theorem linearSmoothingGap_le (D1 D2 σ1 σ2 μ : ℝ) (N : ℕ) (Aop : ℝ)
    (hμ_def : μ = (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 / (σ1 * σ2 * D2)))
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hAop : 0 ≤ Aop) :
    μ * D2 +
        (4 * (1 / (μ * σ2)) * Aop ^ 2 * D1) /
          (σ1 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤
      (4 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
  have hμD2 :=
    linearSmoothingParameter_mul_budget (D1 := D1) (D2 := D2) (σ1 := σ1) (σ2 := σ2) (μ := μ) (Aop := Aop)
      (N := N) hμ_def hD2 hσ1 hσ2
  have hμinv :=
    reciprocal_linearSmoothing_le (D1 := D1) (D2 := D2) (σ1 := σ1) (σ2 := σ2) (μ := μ) (Aop := Aop)
      (N := N) hμ_def hσ1 hσ2 hD1 hD2 hAop
  have hsum :
      μ * D2 +
          (4 * (1 / (μ * σ2)) * Aop ^ 2 * D1) /
            (σ1 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤
        (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) +
          (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
    linarith [hμD2, hμinv]
  calc
    μ * D2 +
        (4 * (1 / (μ * σ2)) * Aop ^ 2 * D1) /
          (σ1 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤
        (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) +
          (2 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := hsum
    _ = (4 * Aop / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) := by
        ring

/-- For nonnegative `a` and `b` and positive `ε`, an iteration factor of at least
`a / ε + √(b / ε)` makes the sum of the inverse-linear and inverse-quadratic rates at most `ε`. -/
public theorem inverseRate_le_of_iteration_bound {a b ε : ℝ} {N : ℕ} (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN : (N : ℝ) + 1 ≥ a / ε + Real.sqrt (b / ε)) :
    a / ((N : ℝ) + 1) + b / ((N : ℝ) + 1) ^ (2 : ℕ) ≤ ε := by
  set t : ℝ := (N : ℝ) + 1 with ht_def
  have htpos : 0 < t := by
    have htpos' : 0 < (N : ℝ) + 1 := by
      exact_mod_cast (Nat.succ_pos N)
    simpa [ht_def] using htpos'
  have htne : t ≠ 0 := ne_of_gt htpos
  set s : ℝ := t - a / ε with hs_def
  have hs : Real.sqrt (b / ε) ≤ s := by
    have hN' : a / ε + Real.sqrt (b / ε) ≤ t := by simpa [ht_def] using hN
    linarith [hN']
  have hs_nonneg : 0 ≤ s := le_trans (Real.sqrt_nonneg _) hs
  have hbε_nonneg : 0 ≤ b / ε := div_nonneg hb (le_of_lt hε)
  have hb_le : b ≤ ε * s ^ (2 : ℕ) := by
    have hsq : (Real.sqrt (b / ε)) ^ (2 : ℕ) ≤ s ^ (2 : ℕ) := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (b / ε) := Real.sqrt_nonneg _
      have hmul := mul_le_mul hs hs hsqrt_nonneg hs_nonneg
      simpa [pow_two] using hmul
    have hsq' : b / ε ≤ s ^ (2 : ℕ) := by
      simpa [Real.sq_sqrt hbε_nonneg] using hsq
    have hmul := mul_le_mul_of_nonneg_left hsq' (le_of_lt hε)
    rwa [mul_div_cancel₀ b hε.ne'] at hmul
  have hb_le' : b ≤ a * s + ε * s ^ (2 : ℕ) := by
    have has_nonneg : 0 ≤ a * s := mul_nonneg ha hs_nonneg
    linarith [hb_le, has_nonneg]
  have ht_as : t = a / ε + s := by simp [hs_def]
  have hineq : a * t + b ≤ ε * t ^ (2 : ℕ) := by
    have hεne : ε ≠ 0 := ne_of_gt hε
    calc
      a * t + b ≤ a * t + (a * s + ε * s ^ (2 : ℕ)) := by
        have h := add_le_add_left hb_le' (a * t)
        simpa [add_assoc, add_left_comm, add_comm] using h
      _ = a * (a / ε + s) + (a * s + ε * s ^ (2 : ℕ)) := by simp [ht_as]
      _ = ε * (a / ε + s) ^ (2 : ℕ) := by
        -- clear the single denominator `ε` and expand
        field_simp [hεne, pow_two]
      _ = ε * t ^ (2 : ℕ) := by simp [ht_as]
  have ht2pos : 0 < t ^ (2 : ℕ) := by
    simpa using (pow_pos htpos 2)
  have hcalc : a / t + b / t ^ (2 : ℕ) = (a * t + b) / t ^ (2 : ℕ) := by
    field_simp [htne, pow_two]
  have hineq' : (a * t + b) / t ^ (2 : ℕ) ≤ ε := by
    exact (div_le_iff₀ ht2pos).2 hineq
  have hfinal : a / t + b / t ^ (2 : ℕ) ≤ ε := by
    calc
      a / t + b / t ^ (2 : ℕ) = (a * t + b) / t ^ (2 : ℕ) := hcalc
      _ ≤ ε := hineq'
  -- rewrite in terms of `t = (N:ℝ) + 1`
  simpa [ht_def] using hfinal

end ReasLib.Optimization.Duality
