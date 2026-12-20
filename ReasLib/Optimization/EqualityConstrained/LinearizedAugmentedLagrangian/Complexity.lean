/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.RunLocalization
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Residual
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Trace
import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.PrefixBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic residual complexity of LALM

On an admissible prefix, Lyapunov descent bounds the sum of squared steps. The KKT
residual comparison then bounds the uniform mean squared residual over successor
iterates 2 through `K` by `C_det / (K - 1)`.

Under the deterministic region condition, the minimum-residual pair in this range
is an approximate KKT pair once the iteration threshold is met. A ceiling budget
gives `O(ε⁻²)` bounds on iterations, exact-gradient evaluations, and exact
Jacobian-induced linear-system solves as the positive tolerance tends to zero.
-/

public section

open scoped BigOperators NNReal

namespace LALM

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {ρ β : ℝ}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}

namespace Run

/-- The deterministic residual-complexity constant `C_det`, independent of the
iteration budget and target tolerance. -/
@[expose] noncomputable def residualComplexityConstant
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) : ℝ :=
  Residual.deterministicComplexityConstant
    (residualComparisonConstant h params.delta params.beta params.rho params.multiplierBound)
    params.delta (run.baseLyapunov h params 1 - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) params.beta

/-- The deterministic complexity constant is the residual comparison coefficient
times the squared radius plus the scaled Lyapunov gap inside the same factor. -/
theorem residualComplexityConstant_def
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    residualComplexityConstant h params run =
      residualComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound *
        (params.delta ^ 2 +
          8 * (run.baseLyapunov h params 1 - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta) := rfl

/-- Under the deterministic-region condition, the deterministic complexity
constant is nonnegative. -/
theorem residualComplexityConstant_nonneg
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    0 ≤ residualComplexityConstant h params run := by
  -- Admissibility of the prefix through iteration one gives a nonnegative gap.
  have hlower := lyapunovLowerBoundValue_le_baseLyapunov h params run
    (baseAllPrefixesAdmissible h params h_region run 1) (Nat.le_refl 1) (Nat.le_refl 1)
  have hgap : 0 ≤ run.baseLyapunov h params 1 -
      lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho :=
    sub_nonneg.mpr hlower
  -- Every factor in the residual comparison constant is nonnegative.
  have hresidualComparison :=
    residualComparisonConstant_nonneg h params.delta params.beta params.rho params.multiplierBound
  -- Multiply the nonnegative comparison factor by the nonnegative energy budget.
  have hbudgetNonneg :
      0 ≤ params.delta ^ 2 +
        8 * (run.baseLyapunov h params 1 - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta := by
    positivity
  rw [residualComplexityConstant_def]
  exact mul_nonneg hresidualComparison hbudgetNonneg

/-- A concrete deterministic iteration budget satisfying the residual threshold,
with two initial iterations included so that the sampled interval is nonempty. -/
@[expose] noncomputable def residualIterationBudget
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (ε : ℝ≥0) : ℕ :=
  Nat.ceil (residualComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2) + 2

/-- The deterministic iteration budget is the ceiling of the exact residual
threshold, followed by two iterations ensuring a nonempty output range. -/
theorem residualIterationBudget_def
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (ε : ℝ≥0) :
    residualIterationBudget h params run ε =
      Nat.ceil (residualComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2) + 2 := rfl

/-- The concrete budget is at least two and meets the exact residual threshold
against the budget minus one. -/
theorem residualIterationBudget_spec
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) (ε : ℝ≥0) :
    2 ≤ residualIterationBudget h params run ε ∧
      residualComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2 ≤
        (residualIterationBudget h params run ε : ℝ) - 1 := by
  -- The two added initial iterations give the natural-number lower bound immediately.
  constructor
  · rw [residualIterationBudget_def]
    omega
  -- The ceiling dominates its real argument, and the extra two leave one unit of slack.
  · rw [residualIterationBudget_def]
    have hceiling := Nat.le_ceil
      (residualComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2)
    norm_num at hceiling ⊢
    linarith

end Run

/-- Adjoining the preceding terms of a nonnegative
sequence costs at most its initial term and one further copy of the sampled sum. -/
private lemma sumAdjacent_le (a : ℕ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    (ha : ∀ k, 0 ≤ a k) :
    (∑ k ∈ Finset.Icc 1 (K - 1), (a k + a (k - 1))) ≤
      a 0 + 2 * ∑ k ∈ Finset.Icc 1 (K - 1), a k := by
  -- Rewrite the closed interval as the half-open interval used by range sums.
  have hinterval : Finset.Icc 1 (K - 1) = Finset.Ico 1 K := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hshift :
      (∑ k ∈ Finset.Icc 1 (K - 1), a (k - 1)) =
        ∑ k ∈ Finset.range (K - 1), a k := by
    rw [hinterval, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    omega
  -- Nonnegativity lets the shorter range embed in the range ending at `K`.
  have hrangeIndex : K - 1 ≤ K := by omega
  have hrange :
      (∑ k ∈ Finset.range (K - 1), a k) ≤ ∑ k ∈ Finset.range K, a k := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hrangeIndex) (fun k _ _ ↦ ha k)
  have honeLeK : 1 ≤ K := by omega
  have hrangeSplit :
      (∑ k ∈ Finset.range K, a k) =
        a 0 + ∑ k ∈ Finset.Icc 1 (K - 1), a k := by
    rw [hinterval, Finset.sum_range_eq_add_Ico a honeLeK]
  -- Split the adjacent sum and apply the shifted-range estimate.
  rw [Finset.sum_add_distrib, hshift]
  linarith

/-- A ceiling of a fixed multiple of `ε⁻²`, with a
fixed additive overhead, is `O(ε⁻²)` as `ε → 0⁺`. -/
private lemma natCeilQuadraticBudget_isBigO (C : ℝ) :
    (fun ε : ℝ≥0 ↦ ((Nat.ceil (C * (ε : ℝ)⁻¹ ^ 2) + 2 : ℕ) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- On the right neighborhood `0 < ε < 1`, the comparison function is at least one.
  refine Asymptotics.IsBigO.of_bound (|C| + 3) ?_
  have hzeroLtOne : (0 : ℝ≥0) < 1 := by norm_num
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hzeroLtOne)] with ε hεpos hεone
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast hεpos
  have hεrealOne : (ε : ℝ) ≤ 1 := by
    exact_mod_cast hεone.le
  have hinverse : 1 ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hεreal).2 hεrealOne
  have hinverseSq : 1 ≤ (ε : ℝ)⁻¹ ^ 2 := by
    nlinarith
  have hinverseSqNonneg : 0 ≤ (ε : ℝ)⁻¹ ^ 2 := sq_nonneg _
  -- For nonnegative `C`, the ceiling estimate is absorbed by `(|C| + 3) ε⁻²`.
  by_cases hC : 0 ≤ C
  · have hargument : 0 ≤ C * (ε : ℝ)⁻¹ ^ 2 :=
      mul_nonneg hC hinverseSqNonneg
    have hceiling := Nat.ceil_lt_add_one hargument
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_ofNat,
      Real.norm_eq_abs, abs_of_nonneg hinverseSqNonneg, abs_of_nonneg hC]
    have hcoefficient : 0 ≤ C + 3 := by positivity
    nlinarith [mul_nonneg hcoefficient (sub_nonneg.mpr hinverseSq)]
  -- For negative `C`, the natural ceiling vanishes and only the fixed overhead remains.
  · have hargument : C * (ε : ℝ)⁻¹ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) hinverseSqNonneg
    have hceiling : Nat.ceil (C * (ε : ℝ)⁻¹ ^ 2) = 0 :=
      Nat.ceil_eq_zero.mpr hargument
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    rw [hceiling, Nat.zero_add, Nat.cast_ofNat, Real.norm_eq_abs,
      abs_of_nonneg htwo, Real.norm_eq_abs, abs_of_nonneg hinverseSqNonneg]
    have hcoefficient : 0 ≤ |C| + 3 := by positivity
    calc
      (2 : ℝ) ≤ |C| + 3 := by linarith [abs_nonneg C]
      _ = (|C| + 3) * 1 := (mul_one _).symm
      _ ≤ (|C| + 3) * (ε : ℝ)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_left hinverseSq hcoefficient

namespace Run

/-- Lyapunov descent telescopes to a bound on all
sampled squared primal steps. -/
private lemma summedStepSq_le_lyapunovGap
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (K : ℕ) (hK : 2 ≤ K) (h_prefix : run.IsAdmissiblePrefix h K) :
    (∑ k ∈ Finset.Icc 1 (K - 1), ‖run.step k‖ ^ 2) ≤
      4 * (run.baseLyapunov h params 1 - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) / params.beta := by
  have hinterval : Finset.Icc 1 (K - 1) = Finset.Ico 1 K := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  -- Sum the one-step descent inequalities over the complete sampled interval.
  have hdescent :
      (∑ k ∈ Finset.Icc 1 (K - 1),
          (params.beta / 4) * ‖run.step k‖ ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 (K - 1),
          (run.baseLyapunov h params k - run.baseLyapunov h params (k + 1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkBounds := Finset.mem_Icc.mp hk
    have hklt : k < K := by omega
    have hstep := baseLyapunovDescent h params run h_prefix hkBounds.1 hklt
    linarith
  -- Range telescoping leaves exactly the initial-to-terminal Lyapunov gap.
  have htelescope :
      (∑ k ∈ Finset.Icc 1 (K - 1),
          (run.baseLyapunov h params k - run.baseLyapunov h params (k + 1))) =
        run.baseLyapunov h params 1 - run.baseLyapunov h params K := by
    have hendpointLeft : 1 + (K - 1) = K := by omega
    have hendpointRight : K - 1 + 1 = K := by omega
    rw [hinterval, Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      hendpointLeft, hendpointRight] using
      (Finset.sum_range_sub' (fun k ↦ run.baseLyapunov h params (k + 1)) (K - 1))
  have hKpos : 1 ≤ K := by omega
  have hlower := lyapunovLowerBoundValue_le_baseLyapunov h params run
    h_prefix hKpos (Nat.le_refl K)
  have henergy :
      (params.beta / 4) *
          (∑ k ∈ Finset.Icc 1 (K - 1), ‖run.step k‖ ^ 2) ≤
        run.baseLyapunov h params 1 - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho := by
    rw [← Finset.mul_sum, htelescope] at hdescent
    linarith
  -- Divide by the positive proximal coefficient.
  have hscalingNonneg : 0 ≤ 4 / (params.beta : ℝ) := by positivity
  calc
    (∑ k ∈ Finset.Icc 1 (K - 1), ‖run.step k‖ ^ 2) =
        (4 / params.beta) *
          ((params.beta / 4) *
            ∑ k ∈ Finset.Icc 1 (K - 1), ‖run.step k‖ ^ 2) := by
      field_simp [run.beta_pos.ne']
    _ ≤ (4 / params.beta) *
        (run.baseLyapunov h params 1 - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) :=
      mul_le_mul_of_nonneg_left henergy hscalingNonneg
    _ = 4 * (run.baseLyapunov h params 1 - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) /
        params.beta := by ring

/-- The minimum squared residual at the successors of transitions `1` through
`K - 1` is at most its uniform finite expectation. -/
theorem min_residual_sq_le_expect
    (run : Run f c ρ β x₀ multiplier₀) (K : ℕ) (hK : 2 ≤ K) :
    (Finset.Icc 1 (K - 1)).inf'
      (Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK))
      (fun k ↦ KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
      𝔼 k ∈ Finset.Icc 1 (K - 1),
        KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 := by
  -- The finite infimum is below every sampled value, hence below their expectation.
  refine Finset.le_expect (Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK)) ?_
  intro k hk
  exact Finset.inf'_le _ hk

/-- The sampled squared residuals are bounded by the
deterministic complexity constant before normalization by the sample count. -/
private lemma sumResidualSq_le_residualComplexityConstant
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (K : ℕ) (hK : 2 ≤ K) (h_prefix : run.IsAdmissiblePrefix h K) :
    (∑ k ∈ Finset.Icc 1 (K - 1),
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
        residualComplexityConstant h params run := by
  have hresidualComparison :=
    residualComparisonConstant_nonneg h params.delta params.beta params.rho params.multiplierBound
  have hbounds := run.admissiblePrefix_bounds h
    params.toAdmissibleParameters.spec.1.1.le
    params.norm_multiplier₀_le params.initialResidual_le
    params.comparisonBound_le params.parameterBound_le K h_prefix
  have hsegments := (run.isAdmissiblePrefix_iff h K).mp h_prefix
  -- Sum the pointwise residual bound using both adjacent steps.
  have hpointwise :
      (∑ k ∈ Finset.Icc 1 (K - 1),
        KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 (K - 1),
        residualComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkBounds := Finset.mem_Icc.mp hk
    have hklt : k < K := by omega
    have hkPrevious : k - 1 < K := by omega
    exact run.residual_sq_le_of_step_bounds h params.delta params.multiplierBound hkBounds.1
      (hsegments k hklt) (hsegments (k - 1) hkPrevious)
      (hbounds.1 k hklt) (hbounds.1 (k - 1) hkPrevious)
      (hbounds.2 k hklt.le) (hbounds.2 (k + 1) (by omega))
  have hadjacent := sumAdjacent_le (fun k ↦ ‖run.step k‖ ^ 2) K hK
    (fun k ↦ sq_nonneg ‖run.step k‖)
  have hsteps := summedStepSq_le_lyapunovGap h params run K hK h_prefix
  have hdeltaNonneg : 0 ≤ (params.delta : ℝ) := by positivity
  have hinitial : ‖run.step 0‖ ^ 2 ≤ params.delta ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hdeltaNonneg).2
      (hbounds.1 0 (by omega))
  -- The adjacent-step estimate and the telescoped energy bound give the deterministic complexity constant.
  calc
    (∑ k ∈ Finset.Icc 1 (K - 1),
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 (K - 1),
          residualComparisonConstant h params.delta params.beta params.rho
            params.multiplierBound *
            (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := hpointwise
    _ = residualComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound *
          ∑ k ∈ Finset.Icc 1 (K - 1),
            (‖run.step k‖ ^ 2 + ‖run.step (k - 1)‖ ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ residualComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (‖run.step 0‖ ^ 2 +
            2 * ∑ k ∈ Finset.Icc 1 (K - 1), ‖run.step k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hadjacent hresidualComparison
    _ ≤ residualComparisonConstant h params.delta params.beta params.rho
          params.multiplierBound *
          (params.delta ^ 2 +
            2 * (4 * (run.baseLyapunov h params 1 - lyapunovLowerBoundValue h.objectiveLower params.multiplierBound params.rho) /
              params.beta)) := by
      gcongr
    _ = residualComplexityConstant h params run := by
      rw [residualComplexityConstant_def]
      ring

/-- On an admissible prefix of length `K`, the uniform expected squared KKT residual
at the sampled successor iterates is at most `C_det / (K - 1)`. -/
theorem expect_residual_sq_le_of_isAdmissiblePrefix
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (K : ℕ) (hK : 2 ≤ K) (h_prefix : run.IsAdmissiblePrefix h K) :
    (𝔼 k ∈ Finset.Icc 1 (K - 1),
        KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
      residualComplexityConstant h params run / ((K : ℝ) - 1) := by
  have hsum :=
    sumResidualSq_le_residualComplexityConstant h params run K hK h_prefix
  have hcard : (Finset.Icc 1 (K - 1)).card = K - 1 := by
    simp only [Nat.card_Icc]
    omega
  have hKnat : 1 < K := by omega
  have hKreal : (1 : ℝ) < K := by exact_mod_cast hKnat
  have hdenominator : 0 < (K : ℝ) - 1 := by
    linarith
  -- Uniform expectation is the residual sum divided by the positive sample count.
  have honeLeK : 1 ≤ K := by omega
  rw [Finset.expect_eq_sum_div_card, hcard, Nat.cast_sub honeLeK, Nat.cast_one]
  exact (div_le_div_iff_of_pos_right hdenominator).2 hsum

/-- Under the deterministic region condition, the uniform expected squared KKT
residual at the sampled successor iterates is at most `C_det / (K - 1)`. -/
theorem expect_residual_sq_le_of_deterministicRegion
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (K : ℕ) (hK : 2 ≤ K) :
    (𝔼 k ∈ Finset.Icc 1 (K - 1),
        KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2) ≤
      residualComplexityConstant h params run / ((K : ℝ) - 1) :=
  expect_residual_sq_le_of_isAdmissiblePrefix h params run K hK
    (baseAllPrefixesAdmissible h params h_region run K)

/-- Once the exact iteration threshold is met, a squared-residual
minimizer in the sampled range is an `ε`-KKT pair. -/
theorem exists_approximatePair_of_residualIterationBound
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (h_region : Base.DeterministicRegionCondition h params)
    (run : Run f c params.rho params.beta x₀ multiplier₀)
    (K : ℕ) (hK : 2 ≤ K) (ε : ℝ≥0) (ε_pos : 0 < ε)
    (h_iterations :
      residualComplexityConstant h params run * ε⁻¹ ^ 2 ≤ (K : ℝ) - 1) :
    ∃ k ∈ Finset.Icc 1 (K - 1),
      IsMinOn
          (fun j ↦ KKT.residual f c (run.point (j + 1)) (run.multiplier (j + 1)) ^ 2)
          (Finset.Icc 1 (K - 1)) k ∧
        KKT.IsApproximatePair f c ε (run.point (k + 1)) (run.multiplier (k + 1)) := by
  have hsample : (Finset.Icc 1 (K - 1)).Nonempty :=
    Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK)
  obtain ⟨k, hk, hmin⟩ := (Finset.Icc 1 (K - 1)).exists_min_image
    (fun j ↦ KKT.residual f c (run.point (j + 1)) (run.multiplier (j + 1)) ^ 2)
    hsample
  refine ⟨k, hk, hmin, ?_⟩
  -- Minimality bounds the chosen squared residual by the uniform expectation.
  have hminExpectation := Finset.le_expect hsample hmin
  have hrate := expect_residual_sq_le_of_deterministicRegion h params h_region run K hK
  have hsquaredRate :
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
        residualComplexityConstant h params run / ((K : ℝ) - 1) :=
    hminExpectation.trans hrate
  have hεreal : 0 < (ε : ℝ) := by
    exact_mod_cast ε_pos
  have hKnat : 1 < K := by omega
  have hKreal : (1 : ℝ) < K := by exact_mod_cast hKnat
  have hdenominator : 0 < (K : ℝ) - 1 := by
    linarith
  -- Multiply the iteration threshold by `ε²` to cancel its inverse-square factor.
  have hiterationsReal :
      residualComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2 ≤
        (K : ℝ) - 1 := by
    simpa only [NNReal.coe_inv] using h_iterations
  have hscaled := mul_le_mul_of_nonneg_right hiterationsReal (sq_nonneg (ε : ℝ))
  have hinverseCancellation :
      residualComplexityConstant h params run * (ε : ℝ)⁻¹ ^ 2 * (ε : ℝ) ^ 2 =
        residualComplexityConstant h params run := by
    field_simp [hεreal.ne']
  rw [hinverseCancellation] at hscaled
  have hconstantDiv :
      residualComplexityConstant h params run / ((K : ℝ) - 1) ≤ (ε : ℝ) ^ 2 := by
    apply (div_le_iff₀ hdenominator).2
    nlinarith
  have hsquared :
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ^ 2 ≤
        (ε : ℝ) ^ 2 := hsquaredRate.trans hconstantDiv
  -- Nonnegativity turns the squared estimate into the aggregate residual bound.
  have hresidualNonneg :
      0 ≤ KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) := by
    rw [KKT.residual_def]
    positivity
  have hresidual :
      KKT.residual f c (run.point (k + 1)) (run.multiplier (k + 1)) ≤ (ε : ℝ) :=
    (sq_le_sq₀ hresidualNonneg ε.coe_nonneg).mp hsquared
  exact KKT.IsApproximatePair.of_residual_le hresidual

/-- At the deterministic budget, for fixed parameters and the
classical multiplier update, the concrete number of LALM iterations is
`O(ε⁻²)` as `ε → 0⁺`. -/
theorem iterationCount_at_residualIterationBudget_isBigO
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    (fun ε : ℝ≥0 ↦
      (run.iterationCount (residualIterationBudget h params run ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- The operational specification identifies the count with the shared ceiling budget.
  simpa only [iterationCount_spec, residualIterationBudget_def] using
    natCeilQuadraticBudget_isBigO (residualComplexityConstant h params run)

/-- At the deterministic budget, for fixed parameters and the
classical multiplier update, the exact-gradient first-order oracle evaluation
count is `O(ε⁻²)` as `ε → 0⁺`. -/
theorem firstOrderOracleEvaluationCount_at_residualIterationBudget_isBigO
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    (fun ε : ℝ≥0 ↦
      (run.firstOrderOracleEvaluationCount (residualIterationBudget h params run ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- One exact gradient evaluation is recorded at each transition in the shared budget.
  simpa only [firstOrderOracleEvaluationCount_spec, residualIterationBudget_def] using
    natCeilQuadraticBudget_isBigO (residualComplexityConstant h params run)

/-- At the deterministic budget, for fixed parameters and the
classical multiplier update, the exact Jacobian-induced linear-system solve
count is `O(ε⁻²)` as `ε → 0⁺`. -/
theorem jacobianLinearSystemSolveCount_at_residualIterationBudget_isBigO
    (h : EqualityConstrained.Regularity f c) (params : _root_.LALM.Parameters h x₀ multiplier₀)
    (run : Run f c params.rho params.beta x₀ multiplier₀) :
    (fun ε : ℝ≥0 ↦
      (run.jacobianLinearSystemSolveCount (residualIterationBudget h params run ε) : ℝ))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ≥0 ↦ (ε : ℝ)⁻¹ ^ 2 := by
  -- One certified Jacobian-induced solve is recorded at each transition in the budget.
  simpa only [jacobianLinearSystemSolveCount_spec, residualIterationBudget_def] using
    natCeilQuadraticBudget_isBigO (residualComplexityConstant h params run)

end Run

end LALM

end
