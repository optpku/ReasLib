/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.SignedMeasure.Convergence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.UnitInterval
import ReasLib.Order.Filter.Diagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonmetrizability of the weak topology on signed measures

The weak topology on signed measures on the closed unit interval is
nonmetrizable. Every fixed multiple of the difference of the Dirac masses
at `1 / (n + 2)` and `2 / (n + 2)` converges weakly to zero. A metric
would allow a diagonal choice of positive multipliers tending to infinity
while preserving convergence. For any such multipliers, interpolation on a
closed set of dyadic and shifted dyadic points gives a bounded continuous
test whose integrals fail to converge to zero.
-/

@[expose] public section

noncomputable section

open Filter
open scoped BoundedContinuousFunction Topology unitInterval

namespace MeasureTheory.SignedMeasure

/-- The reciprocal point `1 / (n + 2)` belongs to the closed unit interval. -/
private lemma reciprocal_nat_add_two_mem_unit_interval (n : ℕ) :
    (((n : ℝ) + 2)⁻¹) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · have hpos : 0 < (n : ℝ) + 2 := by positivity
    exact (inv_le_one₀ hpos).2 (by linarith)

/-- The point `1 / (n + 2)` in the closed unit interval. -/
def reciprocalPoint (n : ℕ) : I :=
  ⟨((n : ℝ) + 2)⁻¹, by exact reciprocal_nat_add_two_mem_unit_interval n⟩

/-- The value of `reciprocalPoint`. -/
theorem reciprocalPoint_val (n : ℕ) :
    ((reciprocalPoint n : I) : ℝ) = ((n : ℝ) + 2)⁻¹ :=
  rfl

/-- The point `2 / (n + 2)` belongs to the closed unit interval. -/
private lemma double_reciprocal_nat_add_two_mem_unit_interval (n : ℕ) :
    ((2 : ℝ) / ((n : ℝ) + 2)) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · have hpos : 0 < (n : ℝ) + 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith

/-- The point `2 / (n + 2)` in the closed unit interval. -/
def doubleReciprocalPoint (n : ℕ) : I :=
  ⟨(2 : ℝ) / ((n : ℝ) + 2), by exact double_reciprocal_nat_add_two_mem_unit_interval n⟩

/-- The value of `doubleReciprocalPoint`. -/
theorem doubleReciprocalPoint_val (n : ℕ) :
    ((doubleReciprocalPoint n : I) : ℝ) =
      (2 : ℝ) / ((n : ℝ) + 2) :=
  rfl

/-- The dyadic point `2^{-n}` belongs to the closed unit interval. -/
private lemma dyadic_inverse_mem_unit_interval (n : ℕ) :
    (((2 : ℝ) ^ n)⁻¹) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
      induction n with
      | zero =>
          norm_num
      | succ n ih =>
          calc
            (1 : ℝ) ≤ (2 : ℝ) ^ n := ih
            _ ≤ (2 : ℝ) ^ n * 2 := by
              nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
            _ = (2 : ℝ) ^ (n + 1) := by ring
    exact (inv_le_one₀ (by positivity : 0 < (2 : ℝ) ^ n)).2 hpow

/-- The dyadic point `2^{-n}` in the closed unit interval. -/
def dyadicPoint (n : ℕ) : I :=
  ⟨((2 : ℝ) ^ n)⁻¹, by exact dyadic_inverse_mem_unit_interval n⟩

/-- The value of `dyadicPoint`. -/
theorem dyadicPoint_val (n : ℕ) :
    ((dyadicPoint n : I) : ℝ) = ((2 : ℝ) ^ n)⁻¹ :=
  rfl

/-- The signed measure obtained by subtracting the Dirac mass at `2 / (n + 2)` from
the Dirac mass at `1 / (n + 2)` on the closed unit interval. -/
def reciprocalDiracDifference (n : ℕ) : SignedMeasure I :=
  (Measure.dirac (reciprocalPoint n)).toSignedMeasure -
    (Measure.dirac (doubleReciprocalPoint n)).toSignedMeasure

/-- The reciprocal Dirac difference expands to the difference of its two Dirac masses. -/
theorem reciprocalDiracDifference_def (n : ℕ) :
    reciprocalDiracDifference n =
      (Measure.dirac (reciprocalPoint n)).toSignedMeasure -
        (Measure.dirac (doubleReciprocalPoint n)).toSignedMeasure :=
  rfl

/-- The two support points of `reciprocalDiracDifference n` are
distinct. -/
private lemma reciprocal_point_ne_double_reciprocal_point (n : ℕ) :
    reciprocalPoint n ≠ doubleReciprocalPoint n := by
  intro h
  have hval :
      (((n : ℝ) + 2)⁻¹ : ℝ) = (2 : ℝ) / ((n : ℝ) + 2) := by
    simpa [reciprocalPoint_val, doubleReciprocalPoint_val] using
      congrArg (fun x : I ↦ (x : ℝ)) h
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  field_simp [hpos.ne'] at hval
  linarith

/-- The weak integral against a real multiple of the reciprocal Dirac difference is the
same multiple of the difference of the two test-function values. -/
theorem weakIntegral_smul_reciprocalDiracDifference (f : I →ᵇ ℝ) (C : ℝ) (n : ℕ) :
    weakIntegral f (C • reciprocalDiracDifference n) =
      C * (f (reciprocalPoint n) - f (doubleReciprocalPoint n)) :=
  weakIntegral_smul_diracDifference f C (reciprocalPoint n) (doubleReciprocalPoint n)

/-- The weak integral against the reciprocal Dirac difference is the test-function value
at the first support point minus its value at the second support point. -/
theorem weakIntegral_reciprocalDiracDifference (f : I →ᵇ ℝ) (n : ℕ) :
    weakIntegral f (reciprocalDiracDifference n) =
      f (reciprocalPoint n) - f (doubleReciprocalPoint n) := by
  simpa using weakIntegral_smul_reciprocalDiracDifference f 1 n

/-- The reciprocal support points converge to `0` in `[0,1]`. -/
private lemma reciprocal_unit_interval_point_tendsto_zero :
    Tendsto reciprocalPoint atTop (𝓝 (0 : I)) := by
  refine tendsto_subtype_rng.2 ?_
  simpa [reciprocalPoint_val, Function.comp_def] using
    (tendsto_mul_add_inv_atTop_nhds_zero 1 2 one_ne_zero).comp tendsto_natCast_atTop_atTop

/-- The doubled reciprocal support points also converge to `0` in
`[0,1]`. -/
private lemma double_reciprocal_unit_interval_point_tendsto_zero :
    Tendsto doubleReciprocalPoint atTop (𝓝 (0 : I)) := by
  refine tendsto_subtype_rng.2 ?_
  simpa [doubleReciprocalPoint_val, div_eq_mul_inv, mul_comm, mul_left_comm,
    mul_assoc] using
    (Filter.Tendsto.const_mul (2 : ℝ)
      ((tendsto_mul_add_inv_atTop_nhds_zero 1 2 one_ne_zero).comp tendsto_natCast_atTop_atTop))

/-- Every bounded continuous test function has vanishing evaluation
difference along the two support-point sequences. -/
private lemma boundedContinuous_reciprocalDifference_tendsto_zero (f : I →ᵇ ℝ) :
    Tendsto
      (fun n ↦ f (reciprocalPoint n) - f (doubleReciprocalPoint n))
      atTop (𝓝 0) := by
  -- Both support-point sequences converge to `0`, so continuity of `f` forces their values to
  -- converge to the same limit.
  have hrec :
      Tendsto (fun n ↦ f (reciprocalPoint n)) atTop (𝓝 (f 0)) :=
    (f.continuous.continuousAt.tendsto).comp reciprocal_unit_interval_point_tendsto_zero
  have hdouble :
      Tendsto (fun n ↦ f (doubleReciprocalPoint n)) atTop (𝓝 (f 0)) :=
    (f.continuous.continuousAt.tendsto).comp double_reciprocal_unit_interval_point_tendsto_zero
  simpa using hrec.sub hdouble

/-- Every fixed real rescaling of the reciprocal Dirac differences converges weakly to zero. -/
theorem weaklyConvergesTo_smul_reciprocalDiracDifference {C : ℝ} :
    weaklyConvergesTo (fun n ↦ C • reciprocalDiracDifference n) 0 := by
  -- Rewrite weak convergence to `0` into convergence of all bounded continuous test integrals.
  rw [weaklyConvergesTo_zero_iff]
  intro f
  -- The weak integral is just a constant multiple of the evaluation difference from the two
  -- support points, and that difference already tends to `0`.
  simpa only [weakIntegral_smul_reciprocalDiracDifference, mul_zero] using
    (Tendsto.const_mul C (boundedContinuous_reciprocalDifference_tendsto_zero f))

/-- If the distances from zero of a fixed positive integer rescaling tend to zero, the
rescaled measures eventually lie in the ball of radius the reciprocal of that integer. -/
private lemma existsMetricThresholdForFixedRescaling
    [MetricSpace (SignedMeasure I)] (k : ℕ)
    (hconv :
      Tendsto
        (fun n ↦
          dist ((((k + 1 : ℝ) • reciprocalDiracDifference n) : SignedMeasure I)) 0)
        atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N,
      dist (((k + 1 : ℝ) • reciprocalDiracDifference n) : SignedMeasure I) 0 <
        ((k + 1 : ℝ)⁻¹) := by
  rcases Metric.tendsto_atTop.1 hconv ((k + 1 : ℝ)⁻¹) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ dist (((k + 1 : ℝ) • reciprocalDiracDifference n) : SignedMeasure I) 0 :=
    dist_nonneg
  simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hN n hn

/-- If the weak topology on signed measures over `[0,1]` is metrizable, there are positive,
monotone rescaling factors tending to infinity for which the reciprocal Dirac differences
still converge weakly to zero. -/
theorem exists_weaklyConvergesTo_rescaling_of_metrizable
    [TopologicalSpace.MetrizableSpace (SignedMeasure I)] :
    ∃ C : ℕ → ℝ,
      Monotone C ∧ Tendsto C atTop atTop ∧ (∀ n, 0 < C n) ∧
        weaklyConvergesTo (fun n ↦ C n • reciprocalDiracDifference n) 0 := by
  let metric : MetricSpace (SignedMeasure I) :=
    TopologicalSpace.metrizableSpaceMetric (SignedMeasure I)
  let pseudo := metric.toPseudoMetricSpace
  let distance := pseudo.toDist.dist
  have hthresholds (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
      distance (((k + 1 : ℝ) • reciprocalDiracDifference n) : SignedMeasure I) 0 <
        ((k + 1 : ℝ)⁻¹) := by
    have hfixed := weaklyConvergesTo_smul_reciprocalDiracDifference (C := (k + 1 : ℝ))
    change Tendsto _ atTop (@nhds _ pseudo.toUniformSpace.toTopologicalSpace 0) at hfixed
    exact @existsMetricThresholdForFixedRescaling metric k
      ((@tendsto_iff_dist_tendsto_zero _ _ pseudo _ _ _).mp hfixed)
  choose N hN using hthresholds
  refine ⟨fun n ↦ Nat.diagonalRescaling N n, ?_, ?_, ?_, ?_⟩
  · -- The diagonal rescaling is monotone on `ℕ`, hence also after coercion to `ℝ`.
    intro m n hmn
    show (Nat.diagonalRescaling N m : ℝ) ≤ Nat.diagonalRescaling N n
    exact_mod_cast Nat.diagonalRescaling_mono N hmn
  · -- Coercing the unbounded natural diagonal sequence preserves convergence to `∞`.
    exact tendsto_natCast_atTop_atTop.comp (Nat.tendsto_diagonalRescaling_atTop N)
  · -- Each diagonal scale is at least `1`.
    intro n
    show (0 : ℝ) < Nat.diagonalRescaling N n
    exact_mod_cast Nat.succ_pos _
  · -- The diagonal metric estimate reduces the varying rescaling back to the fixed-scale bounds.
    change Tendsto _ atTop (@nhds _ pseudo.toUniformSpace.toTopologicalSpace 0)
    refine (@Metric.tendsto_atTop _ _ pseudo _ _ _ _).mpr ?_
    intro ε hε
    have hInv :
        Tendsto (fun n ↦ (((Nat.diagonalRescaling N n : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_diagonalRescaling_atTop N))
    rcases Metric.tendsto_atTop.1 hInv ε hε with ⟨M, hM⟩
    refine ⟨max M (Nat.diagonalThresholdEnvelope N 0), fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : Nat.diagonalThresholdEnvelope N 0 ≤ n := le_trans (le_max_right _ _) hn
    let k := Nat.diagonalRescaling N n - 1
    have hdiag :
        Nat.diagonalThresholdEnvelope N k ≤ n :=
      Nat.diagonalRescaling_spec N hn0
    have hthreshold : N k ≤ n := le_trans (Nat.threshold_le_diagonalThresholdEnvelope N k) hdiag
    have hdist :
        distance
            ((((Nat.diagonalRescaling N n : ℕ) : ℝ) • reciprocalDiracDifference n) :
              SignedMeasure I)
            0 <
          (((Nat.diagonalRescaling N n : ℕ) : ℝ)⁻¹) := by
      simpa [Nat.diagonalRescaling, k] using hN k n hthreshold
    have hsmall :
        (((Nat.diagonalRescaling N n : ℕ) : ℝ)⁻¹) < ε := by
      have hnonneg : 0 ≤ ((Nat.diagonalRescaling N n : ℝ)⁻¹) := by positivity
      simpa [Real.dist_eq, abs_of_nonneg hnonneg]
        using hM n hnM
    exact lt_trans hdist hsmall

/-- The closed subset of `[0,1]` consisting of `0` together with the nodes `2^{-n}`. -/
private def dyadicNodeSet : Set I :=
  Set.insert (0 : I) (Set.range dyadicPoint)

/-- The dyadic points `2^{-n}` converge to `0` in `[0,1]`. -/
private lemma dyadic_unit_interval_point_tendsto_zero :
    Tendsto dyadicPoint atTop (𝓝 (0 : I)) := by
  -- The ambient real coordinates are the reciprocal powers `2^{-n}`.
  refine tendsto_subtype_rng.2 ?_
  simpa [dyadicPoint_val, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))

/-- The dyadic subset `dyadicNodeSet` is closed. -/
private lemma isClosed_dyadicNodeSet : IsClosed dyadicNodeSet := by
  -- The set is the limit point `0` together with the convergent sequence `2^{-n}`.
  exact (dyadic_unit_interval_point_tendsto_zero.isCompact_insert_range).isClosed

/-- The dyadic points are strictly decreasing in their real values. -/
private lemma dyadic_unit_interval_point_strictAnti :
    StrictAnti fun n ↦ ((dyadicPoint n : I) : ℝ) := by
  intro m n hmn
  -- Compare the reciprocals by the strict monotonicity of `n ↦ 2 ^ n`.
  change ((2 : ℝ) ^ n)⁻¹ < ((2 : ℝ) ^ m)⁻¹
  exact (inv_lt_inv₀ (pow_pos zero_lt_two _) (pow_pos zero_lt_two _)).2
    (pow_lt_pow_right₀ one_lt_two hmn)

/-- The dyadic node map is injective. -/
private lemma dyadic_unit_interval_point_injective :
    Function.Injective dyadicPoint := by
  intro m n hmn
  -- The strict antitonicity of the real coordinates rules out collisions.
  apply dyadic_unit_interval_point_strictAnti.injective
  simpa using congrArg (fun x : I ↦ (x : ℝ)) hmn

/-- No dyadic point coincides with `0`. -/
private lemma dyadic_unit_interval_point_ne_zero (n : ℕ) : dyadicPoint n ≠ 0 := by
  intro hzero
  have hreal : (((2 : ℝ) ^ n)⁻¹ : ℝ) = 0 := by
    simpa [dyadicPoint_val] using congrArg (fun x : I ↦ (x : ℝ)) hzero
  exact (inv_ne_zero (pow_ne_zero _ two_ne_zero)) hreal

/-- Reciprocal square roots vanish when the underlying sequence tends
to `∞`. -/
private lemma inverseSqrt_tendsto_zero_of_tendsto_atTop {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop) :
    Tendsto (fun n ↦ (Real.sqrt (C n))⁻¹) atTop (𝓝 0) := by
  -- Push the divergence through `Real.sqrt`, then invert the resulting sequence.
  exact (Real.tendsto_sqrt_atTop.comp hC_top).inv_tendsto_atTop

/-- The prescribed dyadic node values tend to `0` whenever
`C n → ∞`. -/
private lemma dyadicNodeCoefficient_tendsto_zero {C : ℕ → ℝ}
    (hC_pos : ∀ n, 0 < C n) (hC_top : Tendsto C atTop atTop) :
    Tendsto (fun n ↦ (-1 : ℝ) ^ n / Real.sqrt (C n)) atTop (𝓝 0) := by
  -- Remove the alternating sign by passing to absolute values.
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hInv : Tendsto (fun n ↦ (Real.sqrt (C n))⁻¹) atTop (𝓝 0) :=
    inverseSqrt_tendsto_zero_of_tendsto_atTop hC_top
  refine hInv.congr' <| Filter.Eventually.of_forall fun n ↦ ?_
  -- The numerator has absolute value `1`, and the denominator is positive.
  have hsqrt : 0 < Real.sqrt (C n) := Real.sqrt_pos.2 (hC_pos n)
  calc
    (Real.sqrt (C n))⁻¹ = 1 / Real.sqrt (C n) := by rw [one_div]
    _ = |(-1 : ℝ) ^ n| / |Real.sqrt (C n)| := by
      rw [abs_of_nonneg hsqrt.le]
      simp
    _ = |(-1 : ℝ) ^ n / Real.sqrt (C n)| := (abs_div _ _).symm

/-- The shifted geometric point `1 / (3 * 2^n)` belongs to `[0,1]`. -/
private lemma shiftedDyadic_inverse_mem_unit_interval (n : ℕ) :
    ((((3 : ℝ) * 2 ^ n)⁻¹) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · have hdenom : (1 : ℝ) ≤ (3 : ℝ) * 2 ^ n := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity, hpow]
    exact (inv_le_one₀ (by positivity : 0 < (3 : ℝ) * 2 ^ n)).2 hdenom

/-- The shifted geometric node `1 / (3 * 2^n)` in `[0,1]`. -/
private def shiftedDyadicUnitIntervalPoint (n : ℕ) : I :=
  ⟨((3 : ℝ) * 2 ^ n)⁻¹, shiftedDyadic_inverse_mem_unit_interval n⟩

/-- The real value of `shiftedDyadicUnitIntervalPoint`. -/
private theorem shiftedDyadicUnitIntervalPoint_val (n : ℕ) :
    ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) = ((3 : ℝ) * 2 ^ n)⁻¹ :=
  rfl

/-- The sparse subsequence index whose two support points become
consecutive shifted dyadic nodes. -/
private def shiftedDyadicSubsequenceIndex (n : ℕ) : ℕ :=
  3 * 2 ^ (n + 1) - 2

/-- The reciprocal support point at the sparse index is the next
shifted dyadic node. -/
private lemma reciprocal_shiftedDyadicSubsequenceIndex (n : ℕ) :
    reciprocalPoint (shiftedDyadicSubsequenceIndex n) =
      shiftedDyadicUnitIntervalPoint (n + 1) := by
  apply Subtype.ext
  rw [reciprocalPoint_val, shiftedDyadicUnitIntervalPoint_val,
    shiftedDyadicSubsequenceIndex]
  have hdenom : (((3 * 2 ^ (n + 1) - 2 : ℕ) : ℝ) + 2) = (3 : ℝ) * 2 ^ (n + 1) := by
    have hsub : 2 ≤ 3 * 2 ^ (n + 1) := by
      have hpow : 1 ≤ 2 ^ (n + 1) := Nat.succ_le_of_lt (Nat.two_pow_pos _)
      nlinarith
    exact_mod_cast Nat.sub_add_cancel hsub
  rw [hdenom]

/-- The doubled reciprocal support point at the sparse index is the
previous shifted dyadic node. -/
private lemma doubleReciprocal_shiftedDyadicSubsequenceIndex (n : ℕ) :
    doubleReciprocalPoint (shiftedDyadicSubsequenceIndex n) =
      shiftedDyadicUnitIntervalPoint n := by
  apply Subtype.ext
  rw [doubleReciprocalPoint_val, shiftedDyadicUnitIntervalPoint_val,
    shiftedDyadicSubsequenceIndex]
  have hdenom : (((3 * 2 ^ (n + 1) - 2 : ℕ) : ℝ) + 2) = (3 : ℝ) * 2 ^ (n + 1) := by
    have hsub : 2 ≤ 3 * 2 ^ (n + 1) := by
      have hpow : 1 ≤ 2 ^ (n + 1) := Nat.succ_le_of_lt (Nat.two_pow_pos _)
      nlinarith
    exact_mod_cast Nat.sub_add_cancel hsub
  rw [hdenom]
  have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) * 2 ^ n := by
    rw [pow_succ']
  rw [hpow]
  field_simp

/-- The shifted dyadic nodes also converge to `0` in `[0,1]`. -/
private lemma shiftedDyadicUnitIntervalPoint_tendsto_zero :
    Tendsto shiftedDyadicUnitIntervalPoint atTop (𝓝 (0 : I)) := by
  refine tendsto_subtype_rng.2 ?_
  have htop : Tendsto (fun n ↦ (3 : ℝ) * 2 ^ n) atTop atTop := by
    exact Tendsto.const_mul_atTop (show (0 : ℝ) < 3 by norm_num)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  -- The real coordinates are reciprocals of a sequence diverging to `∞`.
  change Tendsto (fun n ↦ ((3 : ℝ) * 2 ^ n)⁻¹) atTop (𝓝 0)
  exact tendsto_inv_atTop_zero.comp htop

/-- The shifted dyadic points are strictly decreasing in their real
coordinates. -/
private lemma shiftedDyadicUnitIntervalPoint_strictAnti :
    StrictAnti fun n ↦ ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) := by
  intro m n hmn
  -- Compare the reciprocals after moving to the real-coordinate formula.
  change ((3 : ℝ) * 2 ^ n)⁻¹ < ((3 : ℝ) * 2 ^ m)⁻¹
  refine (inv_lt_inv₀ (by positivity : 0 < (3 : ℝ) * 2 ^ n)
    (by positivity : 0 < (3 : ℝ) * 2 ^ m)).2 ?_
  have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ n := pow_lt_pow_right₀ one_lt_two hmn
  nlinarith

/-- The shifted dyadic node map is injective. -/
private lemma shiftedDyadicUnitIntervalPoint_injective :
    Function.Injective shiftedDyadicUnitIntervalPoint := by
  intro m n hmn
  apply shiftedDyadicUnitIntervalPoint_strictAnti.injective
  simpa using congrArg (fun x : I ↦ (x : ℝ)) hmn

/-- No shifted dyadic node coincides with `0`. -/
private lemma shiftedDyadicUnitIntervalPoint_ne_zero (n : ℕ) :
    shiftedDyadicUnitIntervalPoint n ≠ 0 := by
  intro hzero
  have hreal : (((3 : ℝ) * 2 ^ n)⁻¹ : ℝ) = 0 := by
    simpa [shiftedDyadicUnitIntervalPoint_val] using congrArg (fun x : I ↦ (x : ℝ)) hzero
  exact (inv_ne_zero (by positivity : (3 : ℝ) * 2 ^ n ≠ 0)) hreal

/-- A shifted dyadic node lies strictly between the neighboring dyadic
nodes `2 ^ (-(n + 2))` and `2 ^ (-(n + 1))`. -/
private lemma dyadic_twoSucc_lt_shiftedDyadicUnitIntervalPoint (n : ℕ) :
    ((dyadicPoint (n + 2) : I) : ℝ) <
      ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) := by
  rw [dyadicPoint_val, shiftedDyadicUnitIntervalPoint_val]
  have hpow : (2 : ℝ) ^ (n + 2) = (4 : ℝ) * 2 ^ n := by
    rw [pow_add, pow_two]
    ring
  rw [hpow]
  exact (inv_lt_inv₀ (by positivity : 0 < (4 : ℝ) * 2 ^ n)
      (by positivity : 0 < (3 : ℝ) * 2 ^ n)).2 <| by
    have : (3 : ℝ) * 2 ^ n < (4 : ℝ) * 2 ^ n := by
      nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
    simpa using this

/-- A shifted dyadic node lies strictly below the preceding dyadic
node `2 ^ (-(n + 1))`. -/
private lemma shiftedDyadicUnitIntervalPoint_lt_dyadic_succ (n : ℕ) :
    ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) <
      ((dyadicPoint (n + 1) : I) : ℝ) := by
  rw [dyadicPoint_val, shiftedDyadicUnitIntervalPoint_val]
  have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) * 2 ^ n := by
    rw [pow_succ']
  rw [hpow]
  exact (inv_lt_inv₀ (by positivity : 0 < (3 : ℝ) * 2 ^ n)
      (by positivity : 0 < (2 : ℝ) * 2 ^ n)).2 <| by
    have : (2 : ℝ) * 2 ^ n < (3 : ℝ) * 2 ^ n := by
      nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
    simpa [mul_comm] using this

/-- The dyadic and shifted geometric node families are disjoint. -/
private lemma dyadic_ne_shiftedDyadicUnitIntervalPoint (m n : ℕ) :
    dyadicPoint m ≠ shiftedDyadicUnitIntervalPoint n := by
  intro h
  have hleft :
      ((dyadicPoint (n + 2) : I) : ℝ) <
        ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) :=
    dyadic_twoSucc_lt_shiftedDyadicUnitIntervalPoint n
  have hright :
      ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) <
        ((dyadicPoint (n + 1) : I) : ℝ) :=
    shiftedDyadicUnitIntervalPoint_lt_dyadic_succ n
  have hreal :
      ((dyadicPoint m : I) : ℝ) =
        ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) := by
    simpa using congrArg (fun x : I ↦ (x : ℝ)) h
  by_cases hm_le : m ≤ n + 1
  · have hm_lt : m < n + 2 := lt_of_le_of_lt hm_le (Nat.lt_succ_self _)
    have hbound :
        ((dyadicPoint (n + 1) : I) : ℝ) ≤
          ((dyadicPoint m : I) : ℝ) := by
      exact dyadic_unit_interval_point_strictAnti.antitone hm_le
    linarith
  · have hmn : n + 2 ≤ m := by
      exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hm_le)
    have hbound :
        ((dyadicPoint m : I) : ℝ) ≤
          ((dyadicPoint (n + 2) : I) : ℝ) := by
      exact dyadic_unit_interval_point_strictAnti.antitone hmn
    linarith

/-- The mixed closed node set used to prescribe both the dyadic interpolation values and the
support-aligned obstruction values. -/
private def obstructionNodeSet : Set I :=
  dyadicNodeSet ∪ Set.range shiftedDyadicUnitIntervalPoint

/-- The mixed node set is closed. -/
private lemma isClosed_obstructionNodeSet : IsClosed obstructionNodeSet := by
  have hshift :
      IsClosed (Set.insert (0 : I) (Set.range shiftedDyadicUnitIntervalPoint)) := by
    -- The shifted dyadic nodes form another sequence converging to `0`.
    exact (shiftedDyadicUnitIntervalPoint_tendsto_zero.isCompact_insert_range).isClosed
  have hrewrite :
      obstructionNodeSet =
        dyadicNodeSet ∪ Set.insert (0 : I) (Set.range shiftedDyadicUnitIntervalPoint) := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Set.mem_insert_of_mem _ hx)
    · intro hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · rcases hx with rfl | hx
        · exact Or.inl (by
            change ((0 : I) = 0 ∨ (0 : I) ∈ Set.range dyadicPoint)
            exact Or.inl rfl)
        · exact Or.inr hx
  -- Rewrite the obstruction set as a union of two closed sets, each carrying the common limit
  -- point `0`.
  rw [hrewrite]
  exact isClosed_dyadicNodeSet.union hshift

/-- The shifted obstruction values also tend to `0` along the shifted
node family. -/
private lemma shiftedDyadicNodeCoefficient_tendsto_zero {C : ℕ → ℝ}
    (hC_pos : ∀ n, 0 < C n) (hC_top : Tendsto C atTop atTop) :
    Tendsto
      (fun n ↦ if Odd n then (Real.sqrt (C (3 * 2 ^ n - 2)))⁻¹ else 0)
      atTop (𝓝 0) := by
  -- The sparse shifted indices tend to `∞`, so the inverse square-root branch tends to `0`; the
  -- parity gate only removes values and is therefore controlled by absolute values.
  have hindex_top : Tendsto (fun n ↦ 3 * 2 ^ n - 2) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
    have hpow_dom : n ≤ 2 ^ n := Nat.le_of_lt n.lt_two_pow_self
    have hpow_le : 2 ^ n ≤ 3 * 2 ^ n - 2 := by
      have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    exact le_trans hpow_dom hpow_le
  have hInv :
      Tendsto (fun n ↦ (Real.sqrt (C (3 * 2 ^ n - 2)))⁻¹) atTop (𝓝 0) :=
    inverseSqrt_tendsto_zero_of_tendsto_atTop (hC_top.comp hindex_top)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hInv
  dsimp
  by_cases hodd : Odd n
  · rw [ite_eq_left hodd]
    simp [abs_of_nonneg, Real.sqrt_nonneg]
  · rw [ite_eq_right hodd]
    simp [Real.sqrt_nonneg]

/-- The punctured obstruction set is exactly the union of the dyadic
and shifted dyadic node families. -/
private lemma mem_obstructionNodeSet_diff_zero_iff {x : I} :
    x ∈ obstructionNodeSet \ ({0} : Set I) ↔
      (∃ n, x = dyadicPoint n) ∨
        ∃ n, x = shiftedDyadicUnitIntervalPoint n := by
  constructor
  · intro hx
    rcases hx.1 with hx | hx
    · change x = 0 ∨ x ∈ Set.range dyadicPoint at hx
      rcases hx with rfl | ⟨n, rfl⟩
      · exact (hx.2 rfl).elim
      · exact Or.inl ⟨n, rfl⟩
    · rcases hx with ⟨n, rfl⟩
      exact Or.inr ⟨n, rfl⟩
  · intro hx
    constructor
    · rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact Or.inl (by
          change dyadicPoint n = 0 ∨
              dyadicPoint n ∈ Set.range dyadicPoint
          exact Or.inr ⟨n, rfl⟩)
      · exact Or.inr (by
          exact ⟨n, rfl⟩)
    · rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · simp [dyadic_unit_interval_point_ne_zero n]
      · simp [shiftedDyadicUnitIntervalPoint_ne_zero n]

/-- The dyadic node `1` is isolated inside the punctured obstruction
set. -/
private lemma dyadicZero_hasSingletonNeighborhood :
    ∃ U : Set I, IsOpen U ∧
      U ∩ (obstructionNodeSet \ ({0} : Set I)) = {dyadicPoint 0} := by
  let a : ℝ := ((dyadicPoint 1 : I) : ℝ)
  let U : Set I := {y : I | a < (y : ℝ)}
  have hUopen : IsOpen U := by
    -- Open rays in the ambient real coordinate restrict to open sets on `[0,1]`.
    simpa [U] using isOpen_lt continuous_const continuous_subtype_val
  refine ⟨U, hUopen, ?_⟩
  ext y
  constructor
  · intro hy
    rcases mem_obstructionNodeSet_diff_zero_iff.mp hy.2 with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · cases m with
      | zero =>
          simp
      | succ m =>
          have hbound :
              ((dyadicPoint (m + 1) : I) : ℝ) ≤
                ((dyadicPoint 1 : I) : ℝ) :=
            dyadic_unit_interval_point_strictAnti.antitone (Nat.succ_le_succ (Nat.zero_le _))
          exact (not_lt_of_ge hbound hy.1).elim
    · have hbound :
          ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) ≤
            ((shiftedDyadicUnitIntervalPoint 0 : I) : ℝ) :=
        shiftedDyadicUnitIntervalPoint_strictAnti.antitone (Nat.zero_le _)
      have hsep :
          ((shiftedDyadicUnitIntervalPoint 0 : I) : ℝ) <
            ((dyadicPoint 1 : I) : ℝ) :=
        shiftedDyadicUnitIntervalPoint_lt_dyadic_succ 0
      have hlt :
          ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) <
            ((dyadicPoint 1 : I) : ℝ) :=
        lt_of_le_of_lt hbound hsep
      exact (not_lt_of_ge hlt.le hy.1).elim
  · rintro rfl
    constructor
    · exact dyadic_unit_interval_point_strictAnti (by omega)
    · exact (mem_obstructionNodeSet_diff_zero_iff).2 <| Or.inl ⟨0, rfl⟩

/-- Every positive dyadic node is isolated inside the punctured
obstruction set. -/
private lemma dyadicSucc_hasSingletonNeighborhood (n : ℕ) :
    ∃ U : Set I, IsOpen U ∧
      U ∩ (obstructionNodeSet \ ({0} : Set I)) = {dyadicPoint (n + 1)} := by
  cases n with
  | zero =>
      let a : ℝ := ((shiftedDyadicUnitIntervalPoint 0 : I) : ℝ)
      let b : ℝ := ((dyadicPoint 0 : I) : ℝ)
      let U : Set I := {y : I | a < (y : ℝ) ∧ (y : ℝ) < b}
      have hUopen : IsOpen U := by
        -- The first positive dyadic node lies between the top dyadic node and the first shifted
        -- node, so that interval isolates it.
        simpa only [U, Set.ofPred_and] using
          (isOpen_lt continuous_const continuous_subtype_val).inter
            (isOpen_lt continuous_subtype_val continuous_const)
      refine ⟨U, hUopen, ?_⟩
      ext y
      constructor
      · intro hy
        rcases mem_obstructionNodeSet_diff_zero_iff.mp hy.2 with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · cases m with
          | zero =>
              exact (not_lt_of_ge le_rfl hy.1.2).elim
          | succ m =>
              cases m with
              | zero =>
                  simp
              | succ m =>
                  have hbound :
                      ((dyadicPoint (m + 2) : I) : ℝ) ≤
                        ((dyadicPoint 2 : I) : ℝ) :=
                    dyadic_unit_interval_point_strictAnti.antitone (by omega)
                  have hsep :
                      ((dyadicPoint 2 : I) : ℝ) <
                        ((shiftedDyadicUnitIntervalPoint 0 : I) : ℝ) :=
                    dyadic_twoSucc_lt_shiftedDyadicUnitIntervalPoint 0
                  have hlt :
                      ((dyadicPoint (m + 2) : I) : ℝ) <
                        ((shiftedDyadicUnitIntervalPoint 0 : I) : ℝ) :=
                    lt_of_le_of_lt hbound hsep
                  exact (not_lt_of_ge hlt.le hy.1.1).elim
        · cases m with
          | zero =>
              exact (not_lt_of_ge le_rfl hy.1.1).elim
          | succ m =>
              have hbound :
                  ((shiftedDyadicUnitIntervalPoint (m + 1) : I) : ℝ) ≤
                    ((shiftedDyadicUnitIntervalPoint 0 : I) : ℝ) :=
                shiftedDyadicUnitIntervalPoint_strictAnti.antitone (Nat.zero_le _)
              exact (not_lt_of_ge hbound hy.1.1).elim
      · rintro rfl
        constructor
        · constructor
          · exact shiftedDyadicUnitIntervalPoint_lt_dyadic_succ 0
          · exact dyadic_unit_interval_point_strictAnti (by omega)
        · exact (mem_obstructionNodeSet_diff_zero_iff).2 <| Or.inl ⟨1, rfl⟩
  | succ n =>
      let a : ℝ := ((shiftedDyadicUnitIntervalPoint (n + 1) : I) : ℝ)
      let b : ℝ := ((shiftedDyadicUnitIntervalPoint n : I) : ℝ)
      let U : Set I := {y : I | a < (y : ℝ) ∧ (y : ℝ) < b}
      have hUopen : IsOpen U := by
        -- Consecutive shifted nodes bound the unique dyadic node between them.
        simpa only [U, Set.ofPred_and] using
          (isOpen_lt continuous_const continuous_subtype_val).inter
            (isOpen_lt continuous_subtype_val continuous_const)
      refine ⟨U, hUopen, ?_⟩
      ext y
      constructor
      · intro hy
        rcases mem_obstructionNodeSet_diff_zero_iff.mp hy.2 with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · by_cases hm_le : m ≤ n + 1
          · have hbound :
                ((dyadicPoint (n + 1) : I) : ℝ) ≤
                  ((dyadicPoint m : I) : ℝ) :=
              dyadic_unit_interval_point_strictAnti.antitone hm_le
            have hsep :
                ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) <
                  ((dyadicPoint (n + 1) : I) : ℝ) :=
              shiftedDyadicUnitIntervalPoint_lt_dyadic_succ n
            have hlt :
                ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) <
                  ((dyadicPoint m : I) : ℝ) :=
              lt_of_lt_of_le hsep hbound
            exact (not_lt_of_ge hlt.le hy.1.2).elim
          · by_cases hm_eq : m = n + 2
            · simp [hm_eq]
            · have hm_ge : n + 3 ≤ m := by omega
              have hbound :
                  ((dyadicPoint m : I) : ℝ) ≤
                    ((dyadicPoint (n + 3) : I) : ℝ) :=
                dyadic_unit_interval_point_strictAnti.antitone hm_ge
              have hsep :
                  ((dyadicPoint (n + 3) : I) : ℝ) <
                    ((shiftedDyadicUnitIntervalPoint (n + 1) : I) : ℝ) :=
                dyadic_twoSucc_lt_shiftedDyadicUnitIntervalPoint (n + 1)
              have hlt :
                  ((dyadicPoint m : I) : ℝ) <
                    ((shiftedDyadicUnitIntervalPoint (n + 1) : I) : ℝ) :=
                lt_of_le_of_lt hbound hsep
              exact (not_lt_of_ge hlt.le hy.1.1).elim
        · by_cases hm_le : m ≤ n
          · have hbound :
                ((shiftedDyadicUnitIntervalPoint n : I) : ℝ) ≤
                  ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) :=
              shiftedDyadicUnitIntervalPoint_strictAnti.antitone hm_le
            exact (not_lt_of_ge hbound hy.1.2).elim
          · have hm_ge : n + 1 ≤ m := by omega
            have hbound :
                ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) ≤
                  ((shiftedDyadicUnitIntervalPoint (n + 1) : I) : ℝ) :=
              shiftedDyadicUnitIntervalPoint_strictAnti.antitone hm_ge
            exact (not_lt_of_ge hbound hy.1.1).elim
      · rintro rfl
        constructor
        · constructor
          · exact shiftedDyadicUnitIntervalPoint_lt_dyadic_succ (n + 1)
          · exact dyadic_twoSucc_lt_shiftedDyadicUnitIntervalPoint n
        · exact (mem_obstructionNodeSet_diff_zero_iff).2 <| Or.inl ⟨n + 2, rfl⟩

/-- Every shifted dyadic node is isolated inside the punctured
obstruction set. -/
private lemma shiftedDyadic_hasSingletonNeighborhood (n : ℕ) :
    ∃ U : Set I, IsOpen U ∧
      U ∩ (obstructionNodeSet \ ({0} : Set I)) = {shiftedDyadicUnitIntervalPoint n} := by
  let a : ℝ := ((dyadicPoint (n + 2) : I) : ℝ)
  let b : ℝ := ((dyadicPoint (n + 1) : I) : ℝ)
  let U : Set I := {y : I | a < (y : ℝ) ∧ (y : ℝ) < b}
  have hUopen : IsOpen U := by
    -- Consecutive dyadic nodes bound the unique shifted node between them.
    simpa only [U, Set.ofPred_and] using
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
  refine ⟨U, hUopen, ?_⟩
  ext y
  constructor
  · intro hy
    rcases mem_obstructionNodeSet_diff_zero_iff.mp hy.2 with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · by_cases hm_le : m ≤ n + 1
      · have hbound :
            ((dyadicPoint (n + 1) : I) : ℝ) ≤
              ((dyadicPoint m : I) : ℝ) :=
          dyadic_unit_interval_point_strictAnti.antitone hm_le
        exact (not_lt_of_ge hbound hy.1.2).elim
      · have hm_ge : n + 2 ≤ m := by omega
        have hbound :
            ((dyadicPoint m : I) : ℝ) ≤
              ((dyadicPoint (n + 2) : I) : ℝ) :=
          dyadic_unit_interval_point_strictAnti.antitone hm_ge
        exact (not_lt_of_ge hbound hy.1.1).elim
    · by_cases hm_lt : m < n
      · have hbound :
            ((dyadicPoint (n + 1) : I) : ℝ) ≤
              ((dyadicPoint (m + 2) : I) : ℝ) :=
          dyadic_unit_interval_point_strictAnti.antitone (by omega)
        have hsep :
            ((dyadicPoint (m + 2) : I) : ℝ) <
              ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) :=
          dyadic_twoSucc_lt_shiftedDyadicUnitIntervalPoint m
        have hlt :
            ((dyadicPoint (n + 1) : I) : ℝ) <
              ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) :=
          lt_of_le_of_lt hbound hsep
        exact (not_lt_of_ge hlt.le hy.1.2).elim
      · by_cases hm_eq : m = n
        · simp [hm_eq]
        · have hm_ge : n + 1 ≤ m := by omega
          have hbound :
              ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) ≤
                ((shiftedDyadicUnitIntervalPoint (n + 1) : I) : ℝ) :=
            shiftedDyadicUnitIntervalPoint_strictAnti.antitone hm_ge
          have hsep :
              ((shiftedDyadicUnitIntervalPoint (n + 1) : I) : ℝ) <
                ((dyadicPoint (n + 2) : I) : ℝ) :=
            shiftedDyadicUnitIntervalPoint_lt_dyadic_succ (n + 1)
          have hlt :
              ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) <
                ((dyadicPoint (n + 2) : I) : ℝ) :=
            lt_of_le_of_lt hbound hsep
          exact (not_lt_of_ge hlt.le hy.1.1).elim
  · rintro rfl
    constructor
    · constructor
      · exact dyadic_twoSucc_lt_shiftedDyadicUnitIntervalPoint n
      · exact shiftedDyadicUnitIntervalPoint_lt_dyadic_succ n
    · exact (mem_obstructionNodeSet_diff_zero_iff).2 <| Or.inr ⟨n, rfl⟩

/-- Every nonzero node in the mixed obstruction set is isolated. -/
private lemma isDiscrete_obstructionNodeSet_diff_zero :
    IsDiscrete (obstructionNodeSet \ ({0} : Set I)) := by
  -- The punctured node set is the disjoint union of three isolated families: the top dyadic node,
  -- the remaining dyadic tail, and the shifted dyadic nodes.
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  rcases mem_obstructionNodeSet_diff_zero_iff.mp hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · cases n with
    | zero =>
        exact dyadicZero_hasSingletonNeighborhood
    | succ n =>
        exact dyadicSucc_hasSingletonNeighborhood n
  · exact shiftedDyadic_hasSingletonNeighborhood n

/-- The common limit point `0` belongs to the obstruction node set. -/
private lemma zero_mem_obstructionNodeSet : (0 : I) ∈ obstructionNodeSet := by
  -- The obstruction set contains the dyadic set, and the dyadic set contains `0`.
  exact Or.inl <| by
    change (0 : I) = 0 ∨ (0 : I) ∈ Set.range dyadicPoint
    exact Or.inl rfl

/-- Every nonzero point of the closed obstruction subtype belongs to
the punctured obstruction set. -/
private lemma mem_obstructionNodeSet_diff_zero_of_ne_zero (x : obstructionNodeSet) (hx0 : (x : I) ≠ 0) :
    (x : I) ∈ obstructionNodeSet \ ({0} : Set I) := by
  -- Keep the ambient membership from the subtype and record the nonzero side condition separately.
  exact ⟨x.property, hx0⟩

/-- The prescribed values on the punctured obstruction-node subtype. -/
private def obstructionNodePuncturedValue {C : ℕ → ℝ} (_hC_pos : ∀ n, 0 < C n) :
    {x : I // x ∈ obstructionNodeSet \ ({0} : Set I)} → ℝ := by
  classical
  exact fun x ↦
    if hdy : ∃ n, (x : I) = dyadicPoint n then
      (-1 : ℝ) ^ Nat.find hdy / Real.sqrt (C (Nat.find hdy))
    else if hshift : ∃ n, (x : I) = shiftedDyadicUnitIntervalPoint n then
      let n := Nat.find hshift
      if Odd n then (Real.sqrt (C (3 * 2 ^ n - 2)))⁻¹ else 0
    else
      0

/-- The punctured value assignment sends dyadic nodes to the
prescribed alternating inverse square-root values. -/
private lemma obstructionNodePuncturedValue_dyadic {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) (n : ℕ) :
    obstructionNodePuncturedValue (C := C) hC_pos
        ⟨dyadicPoint n,
          (mem_obstructionNodeSet_diff_zero_iff).2 <| Or.inl ⟨n, rfl⟩⟩ =
      (-1 : ℝ) ^ n / Real.sqrt (C n) := by
  classical
  -- The dyadic witness is unique, so `Nat.find` recovers the original index.
  have hdy : ∃ m, dyadicPoint n = dyadicPoint m := ⟨n, rfl⟩
  have hfind : Nat.find hdy = n := by
    apply dyadic_unit_interval_point_injective
    exact (Nat.find_spec hdy).symm
  unfold obstructionNodePuncturedValue
  rw [dite_eq_left hdy]
  simp [hfind]

/-- The punctured value assignment sends shifted dyadic nodes to the
parity obstruction values. -/
private lemma obstructionNodePuncturedValue_shifted {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) (n : ℕ) :
    obstructionNodePuncturedValue (C := C) hC_pos
        ⟨shiftedDyadicUnitIntervalPoint n,
          (mem_obstructionNodeSet_diff_zero_iff).2 <| Or.inr ⟨n, rfl⟩⟩ =
      if Odd n then (Real.sqrt (C (3 * 2 ^ n - 2)))⁻¹ else 0 := by
  classical
  -- The shifted node cannot also be dyadic, and injectivity fixes the shifted witness index.
  have hdy :
      ¬ ∃ m, shiftedDyadicUnitIntervalPoint n = dyadicPoint m := by
    rintro ⟨m, hm⟩
    exact (dyadic_ne_shiftedDyadicUnitIntervalPoint m n) hm.symm
  have hshift : ∃ m, shiftedDyadicUnitIntervalPoint n = shiftedDyadicUnitIntervalPoint m := ⟨n, rfl⟩
  have hfind : Nat.find hshift = n := by
    apply shiftedDyadicUnitIntervalPoint_injective
    exact (Nat.find_spec hshift).symm
  unfold obstructionNodePuncturedValue
  rw [dite_eq_right hdy, dite_eq_left hshift]
  simp [hfind]

/-- The closed-subtype obstruction map is obtained by assigning `0` to
the limit point and using the punctured value assignment everywhere else. -/
private def obstructionNodeMap {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) : obstructionNodeSet → ℝ := by
  classical
  exact fun x ↦
    if hx0 : (x : I) = 0 then
      0
    else
      obstructionNodePuncturedValue (C := C) hC_pos
        ⟨(x : I), mem_obstructionNodeSet_diff_zero_of_ne_zero x hx0⟩

/-- Away from the zero node, the closed-subtype map agrees with the
punctured value assignment. -/
private lemma obstructionNodeMap_apply_of_ne_zero {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n)
    {x : obstructionNodeSet} (hx0 : (x : I) ≠ 0) :
    obstructionNodeMap (C := C) hC_pos x =
      obstructionNodePuncturedValue (C := C) hC_pos
        ⟨(x : I), mem_obstructionNodeSet_diff_zero_of_ne_zero x hx0⟩ := by
  classical
  -- The defining `if` immediately reduces on nonzero points.
  simp [obstructionNodeMap, hx0]

/-- The obstruction map vanishes at the zero node. -/
private lemma obstructionNodeMap_zero {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) :
    obstructionNodeMap (C := C) hC_pos ⟨0, zero_mem_obstructionNodeSet⟩ = 0 := by
  classical
  -- The zero branch of the definition is the distinguished update value.
  simp [obstructionNodeMap]

/-- The obstruction map sends dyadic nodes to the prescribed
alternating inverse square-root values. -/
private lemma obstructionNodeMap_dyadic {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) (n : ℕ) :
    obstructionNodeMap (C := C) hC_pos
        ⟨dyadicPoint n, Or.inl <| by
          change dyadicPoint n = 0 ∨
              dyadicPoint n ∈ Set.range dyadicPoint
          exact Or.inr ⟨n, rfl⟩⟩ =
      (-1 : ℝ) ^ n / Real.sqrt (C n) := by
  -- Dyadic nodes are nonzero, so the map reduces to the punctured-value formula.
  have hne : dyadicPoint n ≠ 0 := dyadic_unit_interval_point_ne_zero n
  rw [obstructionNodeMap_apply_of_ne_zero (C := C) hC_pos hne]
  simpa using obstructionNodePuncturedValue_dyadic (C := C) hC_pos n

/-- The obstruction map sends shifted dyadic nodes to the parity
obstruction values. -/
private lemma obstructionNodeMap_shifted {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) (n : ℕ) :
    obstructionNodeMap (C := C) hC_pos
        ⟨shiftedDyadicUnitIntervalPoint n, Or.inr ⟨n, rfl⟩⟩ =
      if Odd n then (Real.sqrt (C (3 * 2 ^ n - 2)))⁻¹ else 0 := by
  -- Shifted nodes are also nonzero, so the punctured-value formula applies unchanged.
  have hne : shiftedDyadicUnitIntervalPoint n ≠ 0 := shiftedDyadicUnitIntervalPoint_ne_zero n
  rw [obstructionNodeMap_apply_of_ne_zero (C := C) hC_pos hne]
  simpa using obstructionNodePuncturedValue_shifted (C := C) hC_pos n

/-- Even shifted dyadic nodes receive the value `0`. -/
private lemma obstructionNodeMap_shifted_even {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) (n : ℕ) :
    obstructionNodeMap (C := C) hC_pos
        ⟨shiftedDyadicUnitIntervalPoint (2 * n), Or.inr ⟨2 * n, rfl⟩⟩ = 0 := by
  -- The parity gate in the shifted formula kills the even nodes.
  have hnotOdd : ¬ Odd (2 * n) := by
    apply Nat.not_odd_iff_even.mpr
    rw [Nat.even_mul]
    exact Or.inl (by decide)
  simpa [obstructionNodeMap_shifted, hnotOdd] using
    obstructionNodeMap_shifted (C := C) hC_pos (2 * n)

/-- Odd shifted dyadic nodes receive the inverse square-root values
used in the sparse blow-up computation. -/
private lemma obstructionNodeMap_shifted_odd {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) (n : ℕ) :
    obstructionNodeMap (C := C) hC_pos
        ⟨shiftedDyadicUnitIntervalPoint (2 * n + 1), Or.inr ⟨2 * n + 1, rfl⟩⟩ =
      (Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))))⁻¹ := by
  -- On odd shifted nodes, the sparse index in the definition matches the blow-up subsequence.
  simpa [shiftedDyadicSubsequenceIndex] using
    obstructionNodeMap_shifted (C := C) hC_pos (2 * n + 1)

/-- Every nonzero obstruction node is a continuity point because it is
isolated inside the closed subtype. -/
private lemma continuousAt_obstructionNodeMap_of_ne_zero {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n)
    {x : obstructionNodeSet} (hx0 : (x : I) ≠ 0) :
    ContinuousAt (obstructionNodeMap (C := C) hC_pos) x := by
  have hx :
      (x : I) ∈ obstructionNodeSet \ ({0} : Set I) :=
    mem_obstructionNodeSet_diff_zero_of_ne_zero x hx0
  obtain ⟨U, hUopen, hUeq⟩ :=
    (isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_obstructionNodeSet_diff_zero) (x : I) hx
  let V : Set obstructionNodeSet := Subtype.val ⁻¹' (U \ ({0} : Set I))
  have hxV : x ∈ V := by
    -- The isolating neighborhood from discreteness still contains `x` after deleting `0`.
    have hxUdiff : (x : I) ∈ U ∩ (obstructionNodeSet \ ({0} : Set I)) := by
      rw [hUeq]
      simp
    exact ⟨hxUdiff.1, hx0⟩
  have hVopen : IsOpen V := by
    -- Pull back the ambient open set `U \ {0}` along the subtype inclusion.
    exact (hUopen.sdiff isClosed_singleton).preimage continuous_subtype_val
  have hVnhds : V ∈ 𝓝 x := hVopen.mem_nhds hxV
  have hEventually :
      obstructionNodeMap (C := C) hC_pos =ᶠ[𝓝 x]
        fun _ ↦ obstructionNodeMap (C := C) hC_pos x := by
    refine Filter.mem_of_superset hVnhds ?_
    intro y hy
    have hyU : (y : I) ∈ U := hy.1
    have hy0 : (y : I) ≠ 0 := hy.2
    have hyPunctured : (y : I) ∈ obstructionNodeSet \ ({0} : Set I) :=
      ⟨y.property, hy0⟩
    have hySingleton : (y : I) ∈ ({(x : I)} : Set I) := by
      have hyInter : (y : I) ∈ U ∩ (obstructionNodeSet \ ({0} : Set I)) := ⟨hyU, hyPunctured⟩
      rw [hUeq] at hyInter
      simpa using hyInter
    have hyx : y = x := by
      apply Subtype.ext
      simpa using hySingleton
    simpa [hyx]
  -- Eventual constancy near an isolated point gives continuity.
  exact hEventually.continuousAt

/-- The obstruction map is continuous at the zero node because both
prescribed coefficient families tend to `0`. -/
private lemma continuousAt_obstructionNodeMap_zero {C : ℕ → ℝ}
    (hC_pos : ∀ n, 0 < C n) (hC_top : Tendsto C atTop atTop) :
    ContinuousAt (obstructionNodeMap (C := C) hC_pos) ⟨0, zero_mem_obstructionNodeSet⟩ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases Metric.tendsto_atTop.1 (dyadicNodeCoefficient_tendsto_zero (C := C) hC_pos hC_top)
      ε hε with ⟨Nd, hNd⟩
  rcases Metric.tendsto_atTop.1 (shiftedDyadicNodeCoefficient_tendsto_zero (C := C) hC_pos hC_top)
      ε hε with ⟨Ns, hNs⟩
  let N := max Nd Ns
  refine ⟨((dyadicPoint (N + 2) : I) : ℝ), ?_, ?_⟩
  · -- The chosen dyadic radius is positive.
    rw [dyadicPoint_val]
    positivity
  · intro x hx
    by_cases hxzero : x = ⟨0, zero_mem_obstructionNodeSet⟩
    · -- At the distinguished zero node, the target value is exactly `0`.
      simpa [hxzero, obstructionNodeMap_zero]
    · have hx0 : (x : I) ≠ 0 := by
        intro hx0'
        apply hxzero
        apply Subtype.ext
        simpa using hx0'
      have hxReal :
          ((x : I) : ℝ) < ((dyadicPoint (N + 2) : I) : ℝ) := by
        have hxI := hx
        change dist (((x : I) : ℝ)) 0 < ((dyadicPoint (N + 2) : I) : ℝ) at hxI
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg x.1.2.1] using hxI
      have hxPunctured :
          (x : I) ∈ obstructionNodeSet \ ({0} : Set I) :=
        mem_obstructionNodeSet_diff_zero_of_ne_zero x hx0
      rcases mem_obstructionNodeSet_diff_zero_iff.mp hxPunctured with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- A sufficiently small dyadic node lies far enough out in the dyadic tail.
        have hmLarge : N + 2 < m := by
          by_contra hnot
          have hmLe : m ≤ N + 2 := Nat.le_of_not_gt hnot
          have hbound :
              ((dyadicPoint (N + 2) : I) : ℝ) ≤
                ((dyadicPoint m : I) : ℝ) :=
            dyadic_unit_interval_point_strictAnti.antitone hmLe
          rw [hm] at hxReal
          exact (not_lt_of_ge hbound hxReal).elim
        have hNle : N ≤ m := le_trans (Nat.le_add_right N 2) (Nat.le_of_lt hmLarge)
        have hNdLe : Nd ≤ m := le_trans (le_max_left _ _) hNle
        have hxEq :
            x =
              ⟨dyadicPoint m, Or.inl <| by
                change dyadicPoint m = 0 ∨
                    dyadicPoint m ∈ Set.range dyadicPoint
                exact Or.inr ⟨m, rfl⟩⟩ := by
          apply Subtype.ext
          simpa using hm
        simpa [hxEq, obstructionNodeMap_dyadic, obstructionNodeMap_zero] using hNd m hNdLe
      · -- A sufficiently small shifted node must also lie in the shifted tail.
        have hmGe : N ≤ m := by
          by_contra hnot
          have hmLt : m < N := Nat.lt_of_not_ge hnot
          have hbound :
              ((shiftedDyadicUnitIntervalPoint N : I) : ℝ) ≤
                ((shiftedDyadicUnitIntervalPoint m : I) : ℝ) :=
            shiftedDyadicUnitIntervalPoint_strictAnti.antitone (Nat.le_of_lt hmLt)
          have hsep :
              ((dyadicPoint (N + 2) : I) : ℝ) <
                ((shiftedDyadicUnitIntervalPoint N : I) : ℝ) :=
            dyadic_twoSucc_lt_shiftedDyadicUnitIntervalPoint N
          rw [hm] at hxReal
          exact (not_lt_of_ge (le_trans hsep.le hbound) hxReal).elim
        have hNsLe : Ns ≤ m := le_trans (le_max_right _ _) hmGe
        have hxEq :
            x = ⟨shiftedDyadicUnitIntervalPoint m, Or.inr ⟨m, rfl⟩⟩ := by
          apply Subtype.ext
          simpa using hm
        simpa [hxEq, obstructionNodeMap_shifted, obstructionNodeMap_zero] using hNs m hNsLe

/-- The obstruction map is continuous on the closed obstruction-node
subtype. -/
private lemma continuous_obstructionNodeMap {C : ℕ → ℝ}
    (hC_pos : ∀ n, 0 < C n) (hC_top : Tendsto C atTop atTop) :
    Continuous (obstructionNodeMap (C := C) hC_pos) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : (x : I) = 0
  · -- The only accumulation point of the node set is `0`, handled by the coefficient limits.
    have hxEq : x = ⟨0, zero_mem_obstructionNodeSet⟩ := by
      apply Subtype.ext
      simpa using hx0
    simpa [hxEq] using continuousAt_obstructionNodeMap_zero (C := C) hC_pos hC_top
  · -- Every nonzero node is isolated in the punctured obstruction set.
    exact continuousAt_obstructionNodeMap_of_ne_zero (C := C) hC_pos hx0

/-- The sparse shifted-dyadic subsequence index tends to `∞`. -/
private lemma shiftedDyadicSubsequenceIndex_tendsto_atTop :
    Tendsto shiftedDyadicSubsequenceIndex atTop atTop := by
  -- The sparse index stays ahead of the identity sequence, so it also tends to `∞`.
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
  -- The exponential term dominates `n`, and the sparse index is even larger.
  have hpow_dom : n ≤ 2 ^ n := Nat.le_of_lt n.lt_two_pow_self
  have hpow_le : 2 ^ n ≤ shiftedDyadicSubsequenceIndex n := by
    rw [shiftedDyadicSubsequenceIndex, pow_succ']
    have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  exact le_trans hpow_dom hpow_le

/-- Along the sparse subsequence whose support points are consecutive
shifted dyadic nodes, the weak integral computes to a square root of the scaling factor. -/
private lemma shiftedDyadicSubsequenceIntegral_blowup {C : ℕ → ℝ}
    (hC_pos : ∀ n, 0 < C n) (f : I →ᵇ ℝ)
    (hf_even : ∀ n, f (shiftedDyadicUnitIntervalPoint (2 * n)) = 0)
    (hf_odd :
      ∀ n,
        f (shiftedDyadicUnitIntervalPoint (2 * n + 1)) =
          (Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))))⁻¹)
    (n : ℕ) :
    weakIntegral f
        (C (shiftedDyadicSubsequenceIndex (2 * n)) •
          reciprocalDiracDifference (shiftedDyadicSubsequenceIndex (2 * n))) =
      Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))) := by
  -- Rewrite the two support points in the sparse subsequence to consecutive shifted dyadic nodes.
  rw [weakIntegral_smul_reciprocalDiracDifference]
  rw [reciprocal_shiftedDyadicSubsequenceIndex (2 * n)]
  rw [doubleReciprocal_shiftedDyadicSubsequenceIndex (2 * n)]
  rw [hf_odd n, hf_even n, sub_zero]
  let m := shiftedDyadicSubsequenceIndex (2 * n)
  have hm_pos : 0 < C m := hC_pos m
  have hsqrt_pos : 0 < Real.sqrt (C m) := Real.sqrt_pos.2 hm_pos
  have hsq : C m = Real.sqrt (C m) * Real.sqrt (C m) := by
    calc
      C m = (Real.sqrt (C m)) ^ 2 := by
        symm
        exact Real.sq_sqrt (le_of_lt hm_pos)
      _ = Real.sqrt (C m) * Real.sqrt (C m) := by ring
  have hfactor :
      C m * (Real.sqrt (C m))⁻¹ =
        (Real.sqrt (C m) * Real.sqrt (C m)) * (Real.sqrt (C m))⁻¹ := by
    nth_rewrite 1 [hsq]
    rfl
  -- Replace `C m` by `(sqrt (C m))^2` so one factor cancels against the inverse square root.
  calc
    C m * (Real.sqrt (C m))⁻¹ = (Real.sqrt (C m) * Real.sqrt (C m)) * (Real.sqrt (C m))⁻¹ :=
      hfactor
    _ = Real.sqrt (C m) := by
      field_simp [hsqrt_pos.ne']

/-- For positive scales `C n` tending to infinity, there is a bounded continuous real test on
`[0,1]` with values `(-1)^n / sqrt (C n)` at `2^{-n}` whose weak integrals against the
rescaled reciprocal Dirac differences fail to converge to zero. Every continuous real function
on the compact interval is bounded. -/
theorem exists_obstructingTest_of_tendsto_atTop
    {C : ℕ → ℝ} (hC_pos : ∀ n, 0 < C n) (hC_top : Tendsto C atTop atTop) :
    ∃ f : I →ᵇ ℝ,
      (∀ n, f (dyadicPoint n) = (-1 : ℝ) ^ n / Real.sqrt (C n)) ∧
        ¬ Tendsto
          (fun n ↦ weakIntegral f (C n • reciprocalDiracDifference n))
          atTop (𝓝 0) := by
  -- Build the prescribed continuous function first on the closed obstruction-node subtype.
  have hCompact : IsCompact obstructionNodeSet := isClosed_obstructionNodeSet.isCompact
  let fClosedCont : C(obstructionNodeSet, ℝ) :=
    { toFun := obstructionNodeMap (C := C) hC_pos
      continuous_toFun := continuous_obstructionNodeMap (C := C) hC_pos hC_top }
  let fClosed : obstructionNodeSet →ᵇ ℝ :=
    @BoundedContinuousFunction.mkOfCompact _ _ _ _ (isCompact_iff_compactSpace.mp hCompact)
      fClosedCont
  obtain ⟨f, _hfNorm, hfRestrict⟩ :=
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed fClosed
      isClosed_obstructionNodeSet
  refine ⟨f, ?_, ?_⟩
  · intro n
    -- Evaluate the Tietze restriction equality at the dyadic subtype point.
    let x : obstructionNodeSet :=
      ⟨dyadicPoint n, Or.inl <| by
        change dyadicPoint n = 0 ∨
            dyadicPoint n ∈ Set.range dyadicPoint
        exact Or.inr ⟨n, rfl⟩⟩
    have hx := congrArg (fun h : obstructionNodeSet →ᵇ ℝ => h x) hfRestrict
    simpa [x, fClosed, fClosedCont, obstructionNodeMap_dyadic,
      BoundedContinuousFunction.domRestrict_apply] using hx
  · intro hTendsto
    have hEvenIndex : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := by
      -- The even subsequence still tends to infinity because it dominates the identity.
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
      simpa [two_mul] using (Nat.le_add_left n n)
    have hSparse :
        Tendsto (fun n : ℕ ↦ shiftedDyadicSubsequenceIndex (2 * n)) atTop atTop :=
      shiftedDyadicSubsequenceIndex_tendsto_atTop.comp hEvenIndex
    have hSparseZero :
        Tendsto
          (fun n ↦
            weakIntegral f
              (C (shiftedDyadicSubsequenceIndex (2 * n)) •
                reciprocalDiracDifference (shiftedDyadicSubsequenceIndex (2 * n))))
          atTop (𝓝 0) :=
      hTendsto.comp hSparse
    have hfEven :
        ∀ n,
          f (shiftedDyadicUnitIntervalPoint (2 * n)) = 0 := by
      intro n
      -- The restriction equality also transfers the even shifted-node values.
      let x : obstructionNodeSet := ⟨shiftedDyadicUnitIntervalPoint (2 * n), Or.inr ⟨2 * n, rfl⟩⟩
      have hx := congrArg (fun h : obstructionNodeSet →ᵇ ℝ => h x) hfRestrict
      simpa [x, fClosed, fClosedCont, obstructionNodeMap_shifted_even,
        BoundedContinuousFunction.domRestrict_apply] using hx
    have hfOdd :
        ∀ n,
          f (shiftedDyadicUnitIntervalPoint (2 * n + 1)) =
            (Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))))⁻¹ := by
      intro n
      -- The odd shifted-node values produce the sparse blow-up along the chosen subsequence.
      let x : obstructionNodeSet :=
        ⟨shiftedDyadicUnitIntervalPoint (2 * n + 1), Or.inr ⟨2 * n + 1, rfl⟩⟩
      have hx := congrArg (fun h : obstructionNodeSet →ᵇ ℝ => h x) hfRestrict
      simpa [x, fClosed, fClosedCont, obstructionNodeMap_shifted_odd,
        BoundedContinuousFunction.domRestrict_apply] using hx
    have hBlowup :
        ∀ n,
          weakIntegral f
              (C (shiftedDyadicSubsequenceIndex (2 * n)) •
                reciprocalDiracDifference (shiftedDyadicSubsequenceIndex (2 * n))) =
            Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))) := by
      intro n
      -- The sparse subsequence turns the weak integral into the square root of the scaling factor.
      exact shiftedDyadicSubsequenceIntegral_blowup (C := C) hC_pos f hfEven hfOdd n
    have hLarge :
        ∀ᶠ n in atTop, 1 < Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))) := by
      -- Along the sparse even subsequence, the scaling factors still diverge to infinity.
      have hEventually :
          ∀ᶠ n in atTop, 2 ≤ C (shiftedDyadicSubsequenceIndex (2 * n)) :=
        (tendsto_atTop.1 (hC_top.comp hSparse)) 2
      filter_upwards [hEventually] with n hn
      have hsqrtNonneg : 0 ≤ Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))) :=
        Real.sqrt_nonneg _
      have hsq :
          Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))) *
              Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n))) =
            C (shiftedDyadicSubsequenceIndex (2 * n)) := by
        simpa [pow_two] using
          (Real.sq_sqrt (le_trans zero_le_two hn) :
            (Real.sqrt (C (shiftedDyadicSubsequenceIndex (2 * n)))) ^ 2 =
              C (shiftedDyadicSubsequenceIndex (2 * n)))
      nlinarith
    rcases Metric.tendsto_atTop.1 hSparseZero 1 zero_lt_one with ⟨N0, hN0⟩
    rcases Filter.eventually_atTop.1 hLarge with ⟨N1, hN1⟩
    let N := max N0 N1
    have hSmall :
        dist
            (weakIntegral f
              (C (shiftedDyadicSubsequenceIndex (2 * N)) •
                reciprocalDiracDifference (shiftedDyadicSubsequenceIndex (2 * N))))
            0 < 1 := hN0 N (le_max_left _ _)
    have hBig :
        1 <
          weakIntegral f
            (C (shiftedDyadicSubsequenceIndex (2 * N)) •
              reciprocalDiracDifference (shiftedDyadicSubsequenceIndex (2 * N))) := by
      rw [hBlowup N]
      exact hN1 N (le_max_right _ _)
    have hNotSmall :
        ¬ dist
            (weakIntegral f
              (C (shiftedDyadicSubsequenceIndex (2 * N)) •
                reciprocalDiracDifference (shiftedDyadicSubsequenceIndex (2 * N))))
            0 < 1 := by
      let s :=
        weakIntegral f
          (C (shiftedDyadicSubsequenceIndex (2 * N)) •
            reciprocalDiracDifference (shiftedDyadicSubsequenceIndex (2 * N)))
      have hAbsGe :
          1 ≤ |s| := by
        exact le_trans hBig.le (le_abs_self s)
      simpa [s, Real.dist_eq, sub_zero] using (not_lt.mpr hAbsGe)
    exact hNotSmall hSmall

/-- The weak topology on signed measures over the closed unit interval is not metrizable. -/
theorem not_metrizableSpace_unitInterval :
    ¬ TopologicalSpace.MetrizableSpace (SignedMeasure I) := by
  intro hmetrizable
  obtain ⟨C, hC_mono, hC_top, hC_pos, hweak⟩ :=
    @exists_weaklyConvergesTo_rescaling_of_metrizable hmetrizable
  obtain ⟨f, hf_nodes, hnot_tendsto⟩ :=
    exists_obstructingTest_of_tendsto_atTop hC_pos hC_top
  have htest :
      Tendsto (fun n ↦ weakIntegral f (C n • reciprocalDiracDifference n)) atTop (𝓝 0) :=
    (weaklyConvergesTo_zero_iff _).mp hweak f
  exact hnot_tendsto htest

end MeasureTheory.SignedMeasure
