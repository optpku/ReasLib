/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import ReasLib.Probability.Process.Stationary

import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Moving averages of integer-time processes

The moving-average transform is the finite linear filter
`∑ i ∈ Finset.range (k + 1), c i * X (n - i)` applied to each real
sample path. Nonnegative coefficients that sum to one give the
moving-average weight condition.

The path transform is measurable and commutes with time shifts, so
filtering a stationary process preserves stationarity. A one-based
coefficient family is supported by inserting a zero at lag zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 9 and 20.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The order-`k` linear filter of a real path on integer time uses the coefficients
`c₀, …, c_k` at lags `0, …, k`. -/
@[expose] noncomputable def movingAveragePathTransform (c : ℕ → ℝ) (k : ℕ) : (ℤ → ℝ) → (ℤ → ℝ) :=
  fun x n ↦ Finset.sum (Finset.range (k + 1)) fun i ↦ c i * x (n - i)

/-- The order-`k` moving-average process applies the linear filter with coefficients
`c₀, …, c_k` to each sample path of `X`. -/
@[expose] noncomputable def movingAverageProcess (X : ℤ → Ω → ℝ) (c : ℕ → ℝ) (k : ℕ) : ℤ → Ω → ℝ :=
  fun n ω ↦ movingAveragePathTransform c k (fun t ↦ X t ω) n

/-- Moving-average weights are nonnegative on the active lag range and sum to one there. -/
@[expose] def IsMovingAverageWeights (c : ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ i ∈ Finset.range (k + 1), 0 ≤ c i) ∧
    Finset.sum (Finset.range (k + 1)) c = 1

/-- `Y` is the moving average of `X` with weights `c₀, …, c_k` if it is the corresponding finite
linear filter and the weights are nonnegative with sum `1`. -/
@[expose] def IsMovingAverageOf (Y X : ℤ → Ω → ℝ) (c : ℕ → ℝ) (k : ℕ) : Prop :=
  Y = movingAverageProcess X c k ∧ IsMovingAverageWeights c k

/-- The moving-average process at time `n` is the finite weighted sum of the inputs at times
`n, …, n - k`. -/
theorem movingAverageProcess_apply (X : ℤ → Ω → ℝ) (c : ℕ → ℝ) (k : ℕ) (n : ℤ) (ω : Ω) :
    movingAverageProcess X c k n ω =
      Finset.sum (Finset.range (k + 1)) fun i ↦ c i * X (n - i) ω := rfl

/-- The coefficient indexed by `i : Fin k` is placed at lag `i + 1`.
The weight is zero at lag zero and at lags greater than `k`. -/
@[expose] noncomputable def movingAverageOneBasedWeights {k : ℕ} (c : Fin k → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if h : i < k then c ⟨i, h⟩ else 0

/-- With zero weight at lag zero, the moving average is the finite sum over positive
lags `1, …, k`. -/
theorem movingAverageProcess_oneBased_apply (Y : ℤ → Ω → ℝ) {k : ℕ}
    (c : Fin k → ℝ) (n : ℤ) (ω : Ω) :
    movingAverageProcess Y (movingAverageOneBasedWeights c) k n ω =
      ∑ l : Fin k, c l * Y (n - (((l : ℕ) + 1 : ℕ) : ℤ)) ω := by
  rw [movingAverageProcess_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ movingAverageOneBasedWeights c i * Y (n - i) ω)
    (k + 1)]
  rw [Fin.sum_univ_succ]
  simp [movingAverageOneBasedWeights]

/-- The order-`k` path filter at coordinate `n` sums the entries of the path at lags `0`
through `k`, weighted by the corresponding coefficients. -/
theorem movingAveragePathTransform_apply (c : ℕ → ℝ) (k : ℕ) (x : ℤ → ℝ) (n : ℤ) :
    movingAveragePathTransform c k x n =
      Finset.sum (Finset.range (k + 1)) fun i ↦ c i * x (n - i) := rfl

/-- If `c₀, …, c_k ≥ 0` and `c₀ + ⋯ + c_k = 1`, then the finite linear filter
`Y_n = ∑_{i=0}^k c_i X_{n-i}` is the moving average of `X` with weights `c₀, …, c_k`. -/
theorem movingAverageProcess_isMovingAverageOf
    (X : ℤ → Ω → ℝ) (c : ℕ → ℝ) (k : ℕ) (hweights : IsMovingAverageWeights c k) :
    IsMovingAverageOf (movingAverageProcess X c k) X c k :=
  ⟨rfl, hweights⟩

/-- The finite moving-average filter on real paths is measurable because each output coordinate
is a finite linear combination of input coordinates. -/
theorem measurable_movingAveragePathTransform (c : ℕ → ℝ) (k : ℕ) :
    Measurable (movingAveragePathTransform c k) := by
  refine Measurable.of_eval fun n ↦ ?_
  change Measurable (fun x : ℤ → ℝ ↦
    Finset.sum (Finset.range (k + 1)) fun i ↦ c i * x (n - i))
  -- Proof comment: the `n`-th output coordinate is a finite linear combination of evaluations of
  -- the input path.
  refine Finset.measurable_sum _ ?_
  intro i hi
  exact measurable_const.mul (measurable_pi_apply (n - i))

/-- The finite moving-average filter commutes with additive shifts on integer time. -/
theorem movingAveragePathTransform_shift
    (c : ℕ → ℝ) (k : ℕ) (s : ℤ) (x : ℤ → ℝ) :
    movingAveragePathTransform c k (fun n ↦ x (s + n)) =
      fun n ↦ movingAveragePathTransform c k x (s + n) := by
  ext n
  -- Proof comment: each summand is evaluated at the same shifted coordinate after reassociating
  -- the integer subtraction.
  simp [movingAveragePathTransform, sub_eq_add_neg, add_assoc]

/-- Applying the deterministic moving-average filter to a sample path gives the corresponding
sample path of the moving-average process. -/
private theorem movingAveragePathTransform_processEq
    (X : ℤ → Ω → ℝ) (c : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    movingAveragePathTransform c k (fun n ↦ X n ω) =
      fun n ↦ movingAverageProcess X c k n ω := by
  -- Proof comment: both sides compute the same finite weighted sum at each output coordinate.
  ext n
  rw [movingAveragePathTransform_apply, movingAverageProcess_apply]

variable [MeasurableSpace Ω]

/-- A finite moving average `Y_n = ∑_{i=0}^k c_i X_{n-i}` of a stationary real-valued process
on integer time is stationary for arbitrary real coefficients. -/
theorem movingAverageProcess_isStationary
    (μ : Measure Ω) (X : ℤ → Ω → ℝ) (c : ℕ → ℝ) (k : ℕ)
    (hX_stationary : IsStationaryProcess X μ) :
    IsStationaryProcess (movingAverageProcess X c k) μ := by
  intro s
  -- Proof comment: transport the stationary path law of `X` through the measurable moving-average
  -- path transform before rewriting back to the process presentation.
  have hpath :
      IdentDistrib
        (fun ω ↦ movingAveragePathTransform c k (fun n ↦ X (s + n) ω))
        (fun ω ↦ movingAveragePathTransform c k (fun n ↦ X n ω))
        μ μ := by
    exact (hX_stationary s).comp (measurable_movingAveragePathTransform c k)
  have hleft :
      (fun ω ↦ movingAveragePathTransform c k (fun n ↦ X (s + n) ω)) =
        fun ω n ↦ movingAverageProcess X c k (s + n) ω := by
    funext ω
    ext n
    -- Proof comment: first commute the shift through the deterministic filter, then identify the
    -- filtered path with the stochastic-process version.
    have hshift :=
      congrFun (movingAveragePathTransform_shift c k s (fun m ↦ X m ω)) n
    have hprocess :=
      congrFun (movingAveragePathTransform_processEq X c k ω) (s + n)
    exact hshift.trans hprocess
  have hright :
      (fun ω ↦ movingAveragePathTransform c k (fun n ↦ X n ω)) =
        fun ω n ↦ movingAverageProcess X c k n ω := by
    funext ω
    exact movingAveragePathTransform_processEq X c k ω
  -- Proof comment: after the two normalization rewrites, the composed path law is exactly the
  -- stationarity statement for the moving-average process.
  simpa [hleft, hright] using hpath

/-- The finite linear filter `X_n = ∑_{l=1}^k c_l Y_{n-l}` of a stationary real-valued
process on integer time is stationary for arbitrary real coefficients. -/
theorem movingAverageProcess_isStationary_of_oneBasedCoefficients
    (μ : Measure Ω) (Y : ℤ → Ω → ℝ) {k : ℕ} (c : Fin k → ℝ)
    (hY_stationary : IsStationaryProcess Y μ) :
    IsStationaryProcess (movingAverageProcess Y (movingAverageOneBasedWeights c) k) μ :=
  movingAverageProcess_isStationary μ Y (movingAverageOneBasedWeights c) k hY_stationary

end ProbabilityTheory
