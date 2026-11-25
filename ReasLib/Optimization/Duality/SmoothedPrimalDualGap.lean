module

/-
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

noncomputable section

open scoped BigOperators

namespace ReasLib.Optimization.Duality

universe u v

variable {E₁ : Type u} {E₂ : Type v}

/-- The increasing weights on `Fin (N + 1)` are `2 (i + 1) / ((N + 1) (N + 2))`. -/
@[expose] public def linearAverageWeights (N : ℕ) : Fin (N + 1) → ℝ :=
  fun i ↦ (2 * (((i : ℕ) : ℝ) + 1)) / (((N : ℝ) + 1) * ((N : ℝ) + 2))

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
  have hsum_nat :
      Finset.sum (Finset.range (N + 1)) (fun i ↦ i + 1) =
        ((N + 1) * (N + 2)) / 2 := by
    have hshift :
        Finset.sum (Finset.range (N + 2)) (fun i ↦ i) =
          Finset.sum (Finset.range (N + 1)) (fun i ↦ i + 1) := by
      simpa using (Finset.sum_range_succ' (fun i : ℕ ↦ i) (N + 1))
    calc
      Finset.sum (Finset.range (N + 1)) (fun i ↦ i + 1)
          = Finset.sum (Finset.range (N + 2)) (fun i ↦ i) := by
              rw [hshift]
      _ = ((N + 2) * ((N + 2) - 1)) / 2 := by
            simpa using (Finset.sum_range_id (N + 2))
      _ = ((N + 1) * (N + 2)) / 2 := by
            simp [Nat.mul_comm]
  have hsum :
      Finset.sum (Finset.range (N + 1)) (fun i ↦ (((i : ℕ) : ℝ) + 1)) =
        (((N : ℝ) + 1) * ((N : ℝ) + 2)) / 2 := by
    -- Cast the natural arithmetic-series identity to `ℝ` only after the finite sum is settled.
    have hsum_cast :
        ((Finset.sum (Finset.range (N + 1)) (fun i ↦ i + 1) : ℕ) : ℝ) =
          ((((N + 1) * (N + 2)) / 2 : ℕ) : ℝ) := by
      exact congrArg (fun t : ℕ ↦ (t : ℝ)) hsum_nat
    calc
      Finset.sum (Finset.range (N + 1)) (fun i ↦ (((i : ℕ) : ℝ) + 1))
          = ((((N + 1) * (N + 2)) / 2 : ℕ) : ℝ) := by
              simpa using hsum_cast
      _ = (((N : ℝ) + 1) * ((N : ℝ) + 2)) / 2 := by
            have htwo_dvd : 2 ∣ (N + 1) * (N + 2) := by
              simpa [Nat.add_assoc] using (Nat.even_mul_succ_self (N + 1)).two_dvd
            have htwo_ne : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num
            rw [Nat.cast_div htwo_dvd htwo_ne]
            norm_num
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

end ReasLib.Optimization.Duality
