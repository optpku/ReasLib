/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomMeasure.Poisson
public import ReasLib.MeasureTheory.Lebesgue.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Polish
import ReasLib.MeasureTheory.Function.TestFunction
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

/-!
# The Laplace functional of a Poisson point process

For a nonnegative measurable test function `g`, the expectation of the extended
exponential of `-∫ g dX` is the exponential of `-∫ (1 - exp (-g)) dν`, where `ν`
is the intensity. The exponential of the negative integral is zero when the integral is
infinite.

On the nonnegative half-line, the point integral is finite with positive probability
if and only if it is almost surely finite, equivalently when `min 1 x` is integrable
against the intensity. The module also gives the Laplace formula for deterministic
nonnegative kernels whose truncation at one is integrable against Lebesgue intensity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped ENNReal Topology NNReal

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The extended-real Laplace kernel is `0` at `∞` and otherwise
equals `exp (-t.toReal)`. -/
@[expose]
def PoissonPointProcess.expNeg (t : ℝ≥0∞) : ℝ :=
  if t = ∞ then 0 else Real.exp (-t.toReal)

/-- The extended-real Laplace kernel vanishes at `∞`. -/
theorem PoissonPointProcess.expNeg_top : PoissonPointProcess.expNeg ∞ = 0 := by
  simp [PoissonPointProcess.expNeg]

/-- At finite inputs the extended Laplace kernel is the exponential of the negative real value. -/
theorem PoissonPointProcess.expNeg_of_ne_top {t : ℝ≥0∞} (ht : t ≠ ∞) :
    PoissonPointProcess.expNeg t = Real.exp (-t.toReal) := by
  simp [PoissonPointProcess.expNeg, ht]

/-- For every real `x`, the Poisson Laplace kernel `1 - exp (-x)` is bounded above by
`min 1 x`. -/
lemma PoissonPointProcess.one_sub_exp_neg_le_min (x : ℝ) :
    1 - Real.exp (-x) ≤ min 1 x := by
  -- the tangent-line bound gives the `≤ x` half of the comparison.
  have hx_le : 1 - Real.exp (-x) ≤ x := by
    linarith [Real.one_sub_le_exp_neg x]
  -- positivity of the exponential gives the uniform `≤ 1` half.
  have h_one : 1 - Real.exp (-x) ≤ 1 := by
    have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    linarith
  exact le_min h_one hx_le

/-- The fixed lower-comparison constant in the Laplace-kernel estimate
is strictly positive. -/
private lemma poissonExpKernelLowerConst_pos :
    0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
  -- `exp (-1 / 2)` is strictly below `1`.
  have hhalf_neg : -(1 / 2 : ℝ) < 0 := by
    norm_num
  have hlt : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    calc
      Real.exp (-(1 / 2 : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr hhalf_neg
      _ = 1 := by simp
  linarith

/-- On `[0, 1]`, the Poisson Laplace kernel dominates a fixed positive
multiple of `x`. -/
private lemma poissonExpKernel_lower_on_unitInterval
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - Real.exp (-(1 / 2 : ℝ))) * x ≤ 1 - Real.exp (-x) := by
  by_cases hhalf : x ≤ 1 / 2
  · -- for small `x`, use the quadratic remainder bound for `exp (-x)`.
    have habs_arg : |(-x : ℝ)| ≤ 1 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hrem :
        |Real.exp (-x) - 1 + x| ≤ x ^ 2 := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, pow_two] using
        (Real.abs_exp_sub_one_sub_id_le habs_arg)
    have hquad :
        Real.exp (-x) - 1 + x ≤ x ^ 2 := by
      exact le_trans (le_abs_self _) hrem
    have hhalfCoeff : 1 - Real.exp (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      have hExpLower : 1 - (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) :=
        Real.one_sub_le_exp_neg (1 / 2 : ℝ)
      linarith
    have hcoeffMul : (1 - Real.exp (-(1 / 2 : ℝ))) * x ≤ x / 2 := by
      nlinarith
    have hlinear : x / 2 ≤ x - x ^ 2 := by
      nlinarith
    linarith
  · -- on `[1 / 2, 1]`, monotonicity yields a uniform positive lower bound.
    have hhalf_lt : 1 / 2 < x := by
      linarith
    have hmono :
        Real.exp (-x) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hconst_le :
        1 - Real.exp (-(1 / 2 : ℝ)) ≤ 1 - Real.exp (-x) := by
      linarith
    have hcoeff_nonneg : 0 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
      exact le_of_lt poissonExpKernelLowerConst_pos
    have hmul_le :
        (1 - Real.exp (-(1 / 2 : ℝ))) * x ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
      nlinarith
    exact le_trans hmul_le hconst_le

/-- On `[0, ∞)`, the Poisson Laplace kernel dominates a fixed positive
multiple of the truncation kernel `x ↦ min 1 x`. -/
private lemma poissonExpKernel_lower_mul_min (x : ℝ) (hx : 0 ≤ x) :
    (1 - Real.exp (-(1 / 2 : ℝ))) * min 1 x ≤ 1 - Real.exp (-x) := by
  by_cases hx1 : x ≤ 1
  · -- on `[0, 1]` the truncation kernel is exactly `x`.
    simpa [min_eq_right hx1] using poissonExpKernel_lower_on_unitInterval x hx hx1
  · -- on `[1, ∞)`, monotonicity gives the same fixed lower bound.
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hmono :
        Real.exp (-x) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hconst_le :
        1 - Real.exp (-(1 / 2 : ℝ)) ≤ 1 - Real.exp (-x) := by
      linarith
    simpa [min_eq_left hx1'] using hconst_le

/-- On finite `NNReal` points, the Poisson exponent kernel is exactly
the `ENNReal` lift of `x ↦ 1 - exp (-x)`. -/
private lemma poissonLaplaceKernel_eq_ofReal (x : NNReal) :
    (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (x : ℝ≥0∞)) =
      ENNReal.ofReal (1 - Real.exp (-(x : ℝ))) := by
  have hExpNonneg : 0 ≤ Real.exp (-(x : ℝ)) := Real.exp_nonneg _
  -- finite `NNReal` inputs reduce `PoissonPointProcess.expNeg` to the ordinary exponential.
  simp [PoissonPointProcess.expNeg, ENNReal.ofReal_sub, hExpNonneg]

/-- The Poisson exponent kernel is integrable exactly when the truncated first-moment
truncation kernel `x ↦ min 1 x` is integrable. -/
private lemma poissonLaplaceKernel_integrable_iff
    (ν : Measure NNReal) :
    Integrable (fun x : NNReal ↦ 1 - Real.exp (-(x : ℝ))) ν ↔
      Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) ν := by
  let k : NNReal → ℝ := fun x ↦ 1 - Real.exp (-(x : ℝ))
  let m : NNReal → ℝ := fun x ↦ min (1 : ℝ) (x : ℝ)
  have hk_nonneg : ∀ x : NNReal, 0 ≤ k x := by
    intro x
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simpa using x.2))
  have hm_nonneg : ∀ x : NNReal, 0 ≤ m x := by
    intro x
    exact le_min zero_le_one x.2
  have hk_meas : AEStronglyMeasurable k ν := by
    have hk_meas' : Measurable k := by
      fun_prop
    exact hk_meas'.aestronglyMeasurable
  have hm_meas : AEStronglyMeasurable m ν := by
    have hm_meas' : Measurable m := by
      fun_prop
    exact hm_meas'.aestronglyMeasurable
  constructor
  · intro hk
    -- the lower comparison upgrades integrability of `k` to integrability of `m`.
    have hscaled :
        Integrable (fun x : NNReal ↦ (1 - Real.exp (-(1 / 2 : ℝ))) * m x) ν := by
      refine Integrable.mono' hk (hm_meas.const_mul _) ?_
      filter_upwards with x
      have hconst_nonneg : 0 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) :=
        le_of_lt poissonExpKernelLowerConst_pos
      have hx :
          (1 - Real.exp (-(1 / 2 : ℝ))) * m x ≤ k x :=
        poissonExpKernel_lower_mul_min (x : ℝ) x.2
      have hx' : |1 - Real.exp (-(1 / 2 : ℝ))| * m x ≤ k x := by
        rw [abs_of_nonneg hconst_nonneg]
        exact hx
      simpa [k, m, Real.norm_eq_abs, Real.norm_of_nonneg (hk_nonneg x),
        Real.norm_of_nonneg (hm_nonneg x)] using hx'
    have hconst_ne : (1 - Real.exp (-(1 / 2 : ℝ))) ≠ 0 := by
      linarith [poissonExpKernelLowerConst_pos]
    have hm' :
        Integrable
          (fun x : NNReal ↦
            (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ *
              ((1 - Real.exp (-(1 / 2 : ℝ))) * m x)) ν :=
      hscaled.const_mul (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹
    -- divide by the strictly positive comparison constant to recover `m`.
    convert hm' using 1
    funext x
    field_simp [hconst_ne]
    ring
  · intro hm
    -- the pointwise upper bound `k ≤ min 1 x` gives the reverse implication.
    refine Integrable.mono' hm hk_meas ?_
    filter_upwards with x
    have hx : k x ≤ m x := PoissonPointProcess.one_sub_exp_neg_le_min (x : ℝ)
    simpa [k, m, Real.norm_of_nonneg (hk_nonneg x), Real.norm_of_nonneg (hm_nonneg x)] using hx

/-- The small Laplace scales are the real reciprocals `s_n = (n + 1)⁻¹`. -/
@[expose]
def PoissonPointProcess.invSuccScale (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- The kernel `PoissonPointProcess.expNeg` is measurable on `ℝ≥0∞`. -/
theorem PoissonPointProcess.measurable_expNeg : Measurable PoissonPointProcess.expNeg := by
  classical
  have hcore : Measurable (fun t : ℝ≥0∞ ↦ Real.exp (-t.toReal)) := by
    fun_prop
  -- rewrite the definition as a singleton-piecewise function.
  change Measurable (({∞} : Set ℝ≥0∞).piecewise (fun _ ↦ 0)
    (fun t ↦ Real.exp (-t.toReal)))
  exact measurable_const.piecewise (measurableSet_singleton ∞) hcore

/-- The extended-real Laplace kernel is pointwise nonnegative. -/
theorem PoissonPointProcess.expNeg_nonneg (t : ℝ≥0∞) : 0 ≤ PoissonPointProcess.expNeg t := by
  by_cases ht : t = ∞
  · -- at `∞` the kernel is exactly `0`.
    simp [PoissonPointProcess.expNeg, ht]
  · -- away from `∞`, the kernel is an ordinary exponential.
    simp [PoissonPointProcess.expNeg, ht]
    exact le_of_lt (Real.exp_pos _)

/-- The extended-real Laplace kernel is bounded above by `1`. -/
theorem PoissonPointProcess.expNeg_le_one (t : ℝ≥0∞) : PoissonPointProcess.expNeg t ≤ 1 := by
  by_cases ht : t = ∞
  · -- the `∞` value is `0`.
    simp [PoissonPointProcess.expNeg, ht]
  · -- on finite inputs, the exponent is nonpositive.
    have hto : 0 ≤ t.toReal := ENNReal.toReal_nonneg
    have hle : Real.exp (-t.toReal) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      linarith
    simpa [PoissonPointProcess.expNeg, ht] using hle

/-- At reciprocal successor scales, the extended Laplace kernel tends to the
finiteness indicator, with limit zero at infinity and one at every finite input. -/
lemma PoissonPointProcess.tendsto_expNeg_invSucc_mul (y : ℝ≥0∞) :
    Filter.Tendsto (fun n : ℕ ↦ PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * y))
      Filter.atTop (nhds (if y = ∞ then (0 : ℝ) else 1)) := by
  by_cases hy : y = ∞
  · -- positive scales keep `∞` fixed, so the sequence is constantly `0`.
    have hconst :
        (fun n : ℕ ↦ PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * y)) =
          fun _ ↦ (0 : ℝ) := by
      funext n
      have hn : 0 < (n : ℝ) + 1 := by
        positivity
      have hs_pos : 0 < PoissonPointProcess.invSuccScale n := by
        simpa [PoissonPointProcess.invSuccScale] using one_div_pos.mpr hn
      have hs_pos' : 0 < ENNReal.ofReal (PoissonPointProcess.invSuccScale n) := ENNReal.ofReal_pos.mpr hs_pos
      simp [hy, PoissonPointProcess.expNeg, ne_of_gt hs_pos']
    rw [hconst]
    simp [hy]
  · -- on finite inputs, rewrite to the ordinary exponential and use continuity.
    have hs : Filter.Tendsto PoissonPointProcess.invSuccScale Filter.atTop (nhds 0) := by
      change Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul :
        Filter.Tendsto (fun n : ℕ ↦ PoissonPointProcess.invSuccScale n * y.toReal) Filter.atTop
          (nhds (0 * y.toReal)) := by
      exact hs.mul tendsto_const_nhds
    have hcont : Continuous (fun r : ℝ ↦ Real.exp (-r)) :=
      Real.continuous_exp.comp continuous_neg
    have hexp :
        Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(PoissonPointProcess.invSuccScale n * y.toReal))) Filter.atTop
          (nhds (Real.exp (-(0 * y.toReal)))) := by
      have hcontAt : ContinuousAt (fun r : ℝ ↦ Real.exp (-r)) (0 * y.toReal) :=
        hcont.continuousAt
      exact hcontAt.tendsto.comp hmul
    have hrewrite :
        (fun n : ℕ ↦ PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * y)) =
          (fun n : ℕ ↦ Real.exp (-(PoissonPointProcess.invSuccScale n * y.toReal))) := by
      funext n
      have hmul_ne_top : ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * y ≠ ∞ :=
        ENNReal.mul_ne_top (by simp [PoissonPointProcess.invSuccScale]) hy
      have hs_nonneg : 0 ≤ PoissonPointProcess.invSuccScale n := by
        have hn : 0 ≤ (n : ℝ) + 1 := by
          positivity
        simpa [PoissonPointProcess.invSuccScale] using one_div_nonneg.mpr hn
      rw [PoissonPointProcess.expNeg, ite_eq_right hmul_ne_top, ENNReal.toReal_mul]
      change Real.exp (-((ENNReal.ofReal (PoissonPointProcess.invSuccScale n)).toReal * y.toReal)) = _
      rw [ENNReal.toReal_ofReal hs_nonneg]
    rw [hrewrite]
    simpa [hy] using hexp

/-- Under a finite measure, the small-scale Laplace integrals of a measurable
extended nonnegative function converge to the real mass of its finiteness event. -/
lemma PoissonPointProcess.tendsto_integral_expNeg_invSucc
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {Y : α → ℝ≥0∞}
    (hY : Measurable Y) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ a, PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y a) ∂μ)
      Filter.atTop (nhds (μ {a | Y a < ∞}).toReal) := by
  let A : Set α := {a | Y a < ∞}
  let G : α → ℝ := Set.indicator A fun _ ↦ (1 : ℝ)
  have hF_meas :
      ∀ n, AEStronglyMeasurable
        (fun a ↦ PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y a)) μ := by
    intro n
    exact (PoissonPointProcess.measurable_expNeg.comp (measurable_const.mul hY)).aestronglyMeasurable
  have h_bound :
      ∀ n, ∀ᵐ a ∂μ, ‖PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y a)‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards with a
    have hnonneg : 0 ≤ PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y a) :=
      PoissonPointProcess.expNeg_nonneg _
    have hle : PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y a) ≤ 1 :=
      PoissonPointProcess.expNeg_le_one _
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have h_lim :
      ∀ᵐ a ∂μ, Filter.Tendsto
        (fun n : ℕ ↦ PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y a))
        Filter.atTop (nhds (G a)) := by
    filter_upwards with a
    by_cases ha : Y a = ∞
    · -- at `∞`, the pointwise limit is `0`.
      simpa [G, A, ha] using PoissonPointProcess.tendsto_expNeg_invSucc_mul (Y a)
    · -- at finite points, the pointwise limit is `1`.
      have ha' : Y a < ∞ := lt_top_iff_ne_top.mpr ha
      simpa [G, A, ha, ha'] using PoissonPointProcess.tendsto_expNeg_invSucc_mul (Y a)
  have hDCT :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : α ↦ (1 : ℝ)) hF_meas (integrable_const 1) h_bound h_lim
  have hA : MeasurableSet A := measurableSet_lt hY measurable_const
  have hG_integral : ∫ a, G a ∂μ = (μ A).toReal := by
    -- integrating the indicator of `A` against a finite measure recovers `μ A`.
    rw [integral_indicator hA]
    simp [A, Measure.real_def]
  simpa [A, G, hG_integral] using hDCT

/-- For every real scale `s ≤ 1` and nonnegative `x`, the scaled Poisson Laplace kernel
`1 - exp (-(s * x))` is bounded above by `min 1 x`. -/
lemma PoissonPointProcess.one_sub_exp_neg_mul_le_min
    (s : ℝ) (hs1 : s ≤ 1) (x : NNReal) :
    1 - Real.exp (-(s * (x : ℝ))) ≤ min (1 : ℝ) (x : ℝ) := by
  have hmul_le : s * (x : ℝ) ≤ (x : ℝ) := by
    nlinarith [x.2, hs1]
  -- `min 1 ·` is monotone in its second argument.
  calc
    1 - Real.exp (-(s * (x : ℝ))) ≤ min 1 (s * (x : ℝ)) := PoissonPointProcess.one_sub_exp_neg_le_min _
    _ ≤ min 1 (x : ℝ) := min_le_min le_rfl hmul_le

/-- At a nonnegative scale, subtracting the extended Laplace kernel from one in
`ENNReal` gives the lift of the ordinary real kernel `1 - exp (-(s * x))`. -/
lemma PoissonPointProcess.laplaceKernel_scale_eq_ofReal (s : ℝ) (hs : 0 ≤ s) (x : NNReal) :
    (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (ENNReal.ofReal (s * (x : ℝ)))) =
      ENNReal.ofReal (1 - Real.exp (-(s * (x : ℝ)))) := by
  have hmul_nonneg : 0 ≤ s * (x : ℝ) := by
    nlinarith [hs, x.2]
  have hExpNonneg : 0 ≤ Real.exp (-(s * (x : ℝ))) := Real.exp_nonneg _
  -- finite `ENNReal.ofReal` inputs reduce the extended-real kernel to the real one.
  simp [PoissonPointProcess.expNeg, hmul_nonneg, ENNReal.ofReal_sub, hExpNonneg]

/-- If the truncation `x ↦ min 1 x` is integrable under a measure on `NNReal`, the
Laplace exponents at reciprocal successor scales converge to zero. -/
lemma PoissonPointProcess.tendsto_integral_one_sub_exp_neg_invSucc
    (ν : Measure NNReal)
    (hInt : Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) ν) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ x : NNReal, (1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ∂ν)
      Filter.atTop (nhds 0) := by
  have hs : Filter.Tendsto PoissonPointProcess.invSuccScale Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h_meas :
      ∀ n, AEStronglyMeasurable
        (fun x : NNReal ↦ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ν := by
    intro n
    have h : Measurable (fun x : NNReal ↦ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) := by
      fun_prop
    exact h.aestronglyMeasurable
  have h_bound :
      ∀ n, ∀ᵐ x : NNReal ∂ν,
        ‖1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))‖ ≤ min (1 : ℝ) (x : ℝ) := by
    intro n
    filter_upwards with x
    have hs1 : PoissonPointProcess.invSuccScale n ≤ 1 := by
      have hn : (0 : ℝ) ≤ n := by
        exact_mod_cast Nat.zero_le n
      have hn' : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        linarith
      simpa [PoissonPointProcess.invSuccScale] using inv_le_one_of_one_le₀ hn'
    have hnonneg : 0 ≤ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ))) := by
      have hs0 : 0 ≤ PoissonPointProcess.invSuccScale n := by
        have hn : 0 ≤ (n : ℝ) + 1 := by
          positivity
        simpa [PoissonPointProcess.invSuccScale] using one_div_nonneg.mpr hn
      have harg_nonneg : 0 ≤ PoissonPointProcess.invSuccScale n * (x : ℝ) := by
        nlinarith [x.2, hs0]
      have hle : Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ))) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        linarith
      exact sub_nonneg.mpr hle
    have hle : 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ))) ≤ min (1 : ℝ) (x : ℝ) :=
      PoissonPointProcess.one_sub_exp_neg_mul_le_min (PoissonPointProcess.invSuccScale n) hs1 x
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have h_lim :
      ∀ᵐ x : NNReal ∂ν,
        Filter.Tendsto
          (fun n : ℕ ↦ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) Filter.atTop
          (nhds 0) := by
    filter_upwards with x
    have hmul :
        Filter.Tendsto (fun n : ℕ ↦ PoissonPointProcess.invSuccScale n * (x : ℝ)) Filter.atTop
          (nhds (0 * (x : ℝ))) := by
      exact hs.mul tendsto_const_nhds
    have hcont : Continuous (fun r : ℝ ↦ 1 - Real.exp (-r)) := by
      exact continuous_const.sub (Real.continuous_exp.comp continuous_neg)
    -- for each fixed `x`, the scale tends to `0`.
    have hcontAt : ContinuousAt (fun r : ℝ ↦ 1 - Real.exp (-r)) (0 * (x : ℝ)) :=
      hcont.continuousAt
    simpa [Function.comp_def] using hcontAt.tendsto.comp hmul
  simpa using
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) h_meas hInt h_bound h_lim

/-- For `s ≥ 0`, the scaled Bernstein kernel `1 - exp (-(s * x))` on `NNReal` is
bounded above by `max 1 s * min 1 x`. -/
lemma PoissonPointProcess.one_sub_exp_neg_mul_le_max_mul_min
    (s : ℝ) (hs : 0 ≤ s) (x : NNReal) :
    1 - Real.exp (-(s * (x : ℝ))) ≤ max 1 s * min (1 : ℝ) (x : ℝ) := by
  by_cases hx1 : (x : ℝ) ≤ 1
  · calc
      1 - Real.exp (-(s * (x : ℝ))) ≤ s * (x : ℝ) := by
        refine le_trans (PoissonPointProcess.one_sub_exp_neg_le_min (s * (x : ℝ))) ?_
        exact min_le_right _ _
      _ ≤ max 1 s * (x : ℝ) := by
        nlinarith [le_max_right 1 s, x.2]
      _ = max 1 s * min (1 : ℝ) (x : ℝ) := by
        rw [min_eq_right hx1]
  · have hx1' : 1 ≤ (x : ℝ) := le_of_not_ge hx1
    calc
      1 - Real.exp (-(s * (x : ℝ))) ≤ 1 := by
        have hpos : 0 < Real.exp (-(s * (x : ℝ))) := Real.exp_pos _
        linarith
      _ ≤ max 1 s * min (1 : ℝ) (x : ℝ) := by
        simpa [min_eq_left hx1'] using (le_max_left (1 : ℝ) s)

/-- For `u > 0`, the scaled Poisson kernel dominates a positive
multiple of `x ↦ min 1 x`. -/
private lemma poissonExpKernel_scale_lower_mul_minOne
    (u : ℝ) (hu_pos : 0 < u) (x : NNReal) :
    ((1 - Real.exp (-(1 / 2 : ℝ))) * min (1 : ℝ) u) * min (1 : ℝ) (x : ℝ) ≤
      1 - Real.exp (-(u * (x : ℝ))) := by
  have hu_nonneg : 0 ≤ u := le_of_lt hu_pos
  have hbase :
      (1 - Real.exp (-(1 / 2 : ℝ))) * min (1 : ℝ) (u * (x : ℝ)) ≤
        1 - Real.exp (-(u * (x : ℝ))) :=
    poissonExpKernel_lower_mul_min (u * (x : ℝ)) (by nlinarith [hu_nonneg, x.2])
  have hscaledMin :
      min (1 : ℝ) u * min (1 : ℝ) (x : ℝ) ≤ min (1 : ℝ) (u * (x : ℝ)) := by
    by_cases hx1 : (x : ℝ) ≤ 1
    · by_cases hu1 : u ≤ 1
      · have hux1 : u * (x : ℝ) ≤ 1 := by
          nlinarith [hu1, x.2]
        rw [min_eq_right hu1, min_eq_right hx1, min_eq_right hux1]
      · have hu1' : 1 ≤ u := le_of_not_ge hu1
        rw [min_eq_left hu1', min_eq_right hx1]
        refine le_min ?_ ?_
        · simpa using hx1
        nlinarith [hu1', x.2]
    · have hx1' : 1 ≤ (x : ℝ) := le_of_not_ge hx1
      by_cases hu1 : u ≤ 1
      · rw [min_eq_right hu1, min_eq_left hx1']
        refine le_min ?_ ?_
        · simpa using hu1
        nlinarith [hu_nonneg, hx1']
      · have hu1' : 1 ≤ u := le_of_not_ge hu1
        have hux1 : 1 ≤ u * (x : ℝ) := by
          nlinarith [hu1', hx1']
        rw [min_eq_left hu1', min_eq_left hx1', min_eq_left hux1]
        simp
  calc
    ((1 - Real.exp (-(1 / 2 : ℝ))) * min (1 : ℝ) u) * min (1 : ℝ) (x : ℝ)
        = (1 - Real.exp (-(1 / 2 : ℝ))) * (min (1 : ℝ) u * min (1 : ℝ) (x : ℝ)) := by
            ring
    _ ≤ (1 - Real.exp (-(1 / 2 : ℝ))) * min (1 : ℝ) (u * (x : ℝ)) := by
          have hconst_nonneg : 0 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) :=
            le_of_lt poissonExpKernelLowerConst_pos
          gcongr
    _ ≤ 1 - Real.exp (-(u * (x : ℝ))) := hbase

/-- For `u > 0`, the scaled Poisson exponent kernel is integrable
exactly when the truncated first-moment kernel is integrable. -/
private lemma poissonLaplaceKernel_scale_integrable_iff
    (ν : Measure NNReal) {u : ℝ} (hu_pos : 0 < u) :
    Integrable (fun x : NNReal ↦ 1 - Real.exp (-(u * (x : ℝ)))) ν ↔
      Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) ν := by
  let k : NNReal → ℝ := fun x ↦ 1 - Real.exp (-(u * (x : ℝ)))
  let m : NNReal → ℝ := fun x ↦ min (1 : ℝ) (x : ℝ)
  have hk_nonneg : ∀ x : NNReal, 0 ≤ k x := by
    intro x
    have hle : Real.exp (-(u * (x : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      nlinarith [le_of_lt hu_pos, x.2]
    exact sub_nonneg.mpr hle
  have hm_nonneg : ∀ x : NNReal, 0 ≤ m x := by
    intro x
    exact le_min zero_le_one x.2
  have hk_meas' : Measurable k := by
    fun_prop
  have hm_meas' : Measurable m := by
    fun_prop
  have hk_meas : AEStronglyMeasurable k ν := by
    exact hk_meas'.aestronglyMeasurable
  have hm_meas : AEStronglyMeasurable m ν := by
    exact hm_meas'.aestronglyMeasurable
  constructor
  · intro hk
    let c : ℝ := (1 - Real.exp (-(1 / 2 : ℝ))) * min (1 : ℝ) u
    have hc_pos : 0 < c := by
      have hmin_pos : 0 < min (1 : ℝ) u := by
        by_cases hu1 : u ≤ 1
        · rw [min_eq_right hu1]
          exact hu_pos
        · have hu1' : 1 ≤ u := le_of_not_ge hu1
          rw [min_eq_left hu1']
          norm_num
      have hconst_pos : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
        poissonExpKernelLowerConst_pos
      positivity
    have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
    have hcm :
        Integrable (fun x : NNReal ↦ c * m x) ν := by
      refine Integrable.mono' hk ((measurable_const.mul hm_meas').aestronglyMeasurable)
        ?_
      filter_upwards with x
      have hle := poissonExpKernel_scale_lower_mul_minOne u hu_pos x
      have hcm_nonneg : 0 ≤ c * m x := mul_nonneg hc_nonneg (hm_nonneg x)
      have hcm_le : c * m x ≤ k x := by
        simpa [c, m] using hle
      have hnorm : ‖c * m x‖ ≤ k x := by
        simpa [Real.norm_of_nonneg hcm_nonneg] using hcm_le
      simpa [k, Real.norm_of_nonneg (hk_nonneg x)] using hnorm
    have hm' : Integrable (fun x : NNReal ↦ c⁻¹ * (c * m x)) ν := hcm.const_mul c⁻¹
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    convert hm' using 1
    funext x
    field_simp [hc_ne]
    ring
  · intro hm
    have hdom :
        Integrable (fun x : NNReal ↦ max 1 u * m x) ν :=
      hm.const_mul (max 1 u)
    refine Integrable.mono' hdom hk_meas ?_
    filter_upwards with x
    have hle := PoissonPointProcess.one_sub_exp_neg_mul_le_max_mul_min u (le_of_lt hu_pos) x
    have hmax_nonneg : 0 ≤ max 1 u := le_trans zero_le_one (le_max_left 1 u)
    have hdom_nonneg : 0 ≤ max 1 u * m x := mul_nonneg hmax_nonneg (hm_nonneg x)
    simpa [k, m, Real.norm_of_nonneg (hk_nonneg x), Real.norm_of_nonneg hdom_nonneg] using hle

/-- The one-dimensional Poisson stochastic integral is the identity
integral `∫ x X(dx)` on `NNReal`. -/
@[expose]
def PoissonPointProcess.pointIntegral (X : Ω → Measure NNReal) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, (x : ℝ≥0∞) ∂ X ω

/-- Unfolding `PoissonPointProcess.pointIntegral` recovers the defining nonnegative
Lebesgue integral. -/
theorem PoissonPointProcess.pointIntegral_def (X : Ω → Measure NNReal) (ω : Ω) :
    PoissonPointProcess.pointIntegral X ω = ∫⁻ x, (x : ℝ≥0∞) ∂ X ω := by
  -- the stochastic integral notation is defined by this `lintegral`.
  rfl

/-- The integral of the identity against a Poisson point process on `NNReal` is measurable. -/
theorem PoissonPointProcess.measurable_pointIntegral
    {P : ProbabilityMeasure Ω} {ν : Measure NNReal} {X : Ω → Measure NNReal}
    (hX : IsPoissonPointProcess ν P X) : Measurable (PoissonPointProcess.pointIntegral X) :=
  (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp hX.1.measurable

/-- A nonzero simple-function fiber lies inside the support of the
simple function. -/
private lemma simpleFuncFiber_subset_support
    {E β : Type*} [MeasurableSpace E] [Zero β] {s : MeasureTheory.SimpleFunc E β} {r : β} (hr : r ≠ 0) :
    s ⁻¹' {r} ⊆ Function.support s := by
  intro x hx
  have hsx : s x = r := by
    simpa using hx
  -- a point in a nonzero fiber cannot lie outside the support.
  simpa [Function.mem_support, hsx] using hr

/-- A finite nonnegative step function integrates to the corresponding
finite sum of cell masses. -/
private lemma stepLintegral_eq_fintypeSum
    {E ι : Type*} [MeasurableSpace E] [Fintype ι] {ν : Measure E} (A : ι → Set E) (a : ι → NNReal)
    (hA : ∀ i, MeasurableSet (A i)) :
    ∫⁻ x, ∑ i, (A i).indicator (fun _ ↦ (a i : ℝ≥0∞)) x ∂ν =
      ∑ i, (a i : ℝ≥0∞) * ν (A i) := by
  classical
  calc
    ∫⁻ x, ∑ i, (A i).indicator (fun _ ↦ (a i : ℝ≥0∞)) x ∂ν
        = ∑ i, ∫⁻ x, (A i).indicator (fun _ ↦ (a i : ℝ≥0∞)) x ∂ν := by
            simpa using
              (lintegral_finsetSum Finset.univ
                (fun i _ ↦
                  (show Measurable (fun x ↦ (A i).indicator (fun _ ↦ (a i : ℝ≥0∞)) x) from
                    measurable_const.indicator (hA i))))
    _ = ∑ i, (a i : ℝ≥0∞) * ν (A i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lintegral_indicator_const (hA i)]

/-- A finite real step function with finite cell masses integrates to
the corresponding finite real sum. -/
private lemma stepIntegral_eq_fintypeSum
    {E ι : Type*} [MeasurableSpace E] [Fintype ι] {ν : Measure E} (A : ι → Set E) (c : ι → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hA_finite : ∀ i, ν (A i) ≠ ⊤) :
    ∫ x, ∑ i, (A i).indicator (fun _ ↦ c i) x ∂ν =
      ∑ i, c i * (ν (A i)).toReal := by
  classical
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const (c i) (hA i), Measure.real_def]
    simpa [smul_eq_mul, mul_comm]
  · intro i _
    have hAi_lt_top : ν (A i) < ∞ := lt_top_iff_ne_top.mpr (hA_finite i)
    have hIntOn : IntegrableOn (fun _ : E ↦ c i) (A i) ν := by
      refine IntegrableOn.of_bound hAi_lt_top stronglyMeasurable_const.aestronglyMeasurable
        ‖c i‖ ?_
      exact Filter.Eventually.of_forall fun _ ↦ le_rfl
    -- finite mass on each cell makes the constant-on-cell summand integrable.
    exact hIntOn.integrable_indicator (hA i)

/-- Bounded measurable cells of finite intensity have almost surely finite
Poisson point-process counts. -/
private lemma count_ae_ltTop_of_finite_intensity
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [Bornology E]
    (P : ProbabilityMeasure Ω) (ν : Measure E) (X : Ω → Measure E)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    {A : Set E} (hA : MeasurableSet A) (hA_bdd : Bornology.IsBounded A)
    (hA_finite : ν A ≠ ∞) :
    ∀ᵐ ω ∂(P : Measure Ω), X ω A < ∞ := by
  have hLaw :
      HasLaw (fun ω ↦ X ω A)
        (Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure (ν A).toNNReal))
        (P : Measure Ω) :=
    hX.2.2.2 hA hA_bdd hA_finite
  have hNatLaw :
      HasLaw (fun n : ℕ ↦ (n : ℝ≥0∞))
        (Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure (ν A).toNNReal))
        (poissonMeasure (ν A).toNNReal) := by
    refine ⟨(measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).aemeasurable, ?_⟩
    rfl
  have hFiniteMap :
      ∀ᵐ x ∂(Measure.map (fun n : ℕ ↦ (n : ℝ≥0∞)) (poissonMeasure (ν A).toNNReal)), x < ∞ := by
    -- every point of the pushed Poisson count law comes from a natural number.
    exact (hNatLaw.ae_iff (p := fun x : ℝ≥0∞ ↦ x < ∞) (by fun_prop)).1 <|
      Filter.Eventually.of_forall fun n : ℕ ↦ ENNReal.natCast_lt_top n
  -- transport finiteness from the explicit Poisson law back to the PPP count.
  exact (hLaw.ae_iff (p := fun x : ℝ≥0∞ ↦ x < ∞) (by fun_prop)).2 hFiniteMap

/-- Bounded measurable cells on the nonnegative half-line have almost surely finite counts. -/
private lemma poissonPointProcess_count_ae_ltTop
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal) (X : Ω → Measure NNReal)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    {A : Set NNReal} (hA : MeasurableSet A) (hA_bdd : Bornology.IsBounded A) :
    ∀ᵐ ω ∂(P : Measure Ω), X ω A < ∞ :=
  count_ae_ltTop_of_finite_intensity P ν X hX hA hA_bdd
    (@Bornology.IsBounded.measure_lt_top _ _ _ _ ν
      (@isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ ν hX.2.2.1) _ hA_bdd).ne

/-- A bounded-support simple nonnegative integrand already satisfies the
finite-cell Laplace transform formula when its support has finite intensity. -/
private lemma simpleFuncLaplaceTransformNNReal
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [Bornology E]
    (P : ProbabilityMeasure Ω) (ν : Measure E) (X : Ω → Measure E)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    (s : MeasureTheory.SimpleFunc E NNReal)
    (hsupport_bdd : Bornology.IsBounded (Function.support s))
    (hsupport_finite : ν (Function.support s) < ∞) :
    ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (s y : ENNReal) ∂ X ω) ∂(P : Measure Ω) =
      Real.exp (∫ y : E, (Real.exp (-(s y : ℝ)) - 1) ∂ν) := by
  classical
  let values : Finset NNReal := s.range.filter fun r ↦ r ≠ 0
  let A : values → Set E := fun i ↦ s ⁻¹' {i.1}
  let a : values → NNReal := fun i ↦ i.1
  have hA : ∀ i : values, MeasurableSet (A i) := by
    intro i
    simpa [A] using s.measurableSet_preimage ({i.1} : Set NNReal)
  have hsubset (i : values) : A i ⊆ Function.support s :=
    simpleFuncFiber_subset_support (r := i.1) (Finset.mem_filter.mp i.2).2
  have hA_bdd (i : values) : Bornology.IsBounded (A i) := hsupport_bdd.subset (hsubset i)
  have hA_finite (i : values) : ν (A i) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (hsubset i)) hsupport_finite).ne
  have hdisj : Pairwise (fun i j : values ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    apply hij
    apply Subtype.ext
    have hxi : s x = i.1 := by
      simpa [A] using hx
    have hxj : s x = j.1 := by
      simpa [A] using hx'
    exact hxi.symm.trans hxj
  have hsampleFun :
      (fun y : E ↦ ∑ i : values, (A i).indicator (fun _ ↦ (a i : ℝ≥0∞)) y) =
        fun y ↦ (s y : ℝ≥0∞) := by
    funext y
    by_cases hy0 : s y = 0
    · have hterm_zero :
          ∀ i : values, (A i).indicator (fun _ ↦ (a i : ℝ≥0∞)) y = 0 := by
        intro i
        have hne0 : i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
        have hy_not : y ∉ A i := by
          intro hy
          have hsy : s y = i.1 := by
            simpa [A] using hy
          exact hne0 (hsy.symm.trans hy0)
        simp [A, a, hy_not]
      simp [hy0, hterm_zero]
    · let i0 : values := ⟨s y, Finset.mem_filter.2 ⟨s.mem_range_self y, hy0⟩⟩
      have hsum :
          ∑ i : values, (A i).indicator (fun _ ↦ (a i : ℝ≥0∞)) y = (a i0 : ℝ≥0∞) := by
        rw [Finset.sum_eq_single i0]
        · simp [A, a, i0]
        · intro j hj hji
          have hy_not : y ∉ A j := by
            intro hy
            have hsy : s y = j.1 := by
              simpa [A] using hy
            exact hji (Subtype.ext (by simpa [i0] using hsy.symm))
          simp [A, a, hy_not]
        · intro hi0
          exact False.elim (hi0 (Finset.mem_univ i0))
      simpa [a, i0] using hsum
  have hcenteredFun :
      (fun y : E ↦
        ∑ i : values, (A i).indicator (fun _ ↦ Real.exp (-(a i : ℝ)) - 1) y) =
        fun y ↦ Real.exp (-(s y : ℝ)) - 1 := by
    funext y
    by_cases hy0 : s y = 0
    · have hterm_zero :
          ∀ i : values, (A i).indicator (fun _ ↦ Real.exp (-(a i : ℝ)) - 1) y = 0 := by
        intro i
        have hne0 : i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
        have hy_not : y ∉ A i := by
          intro hy
          have hsy : s y = i.1 := by
            simpa [A] using hy
          exact hne0 (hsy.symm.trans hy0)
        simp [A, a, hy_not]
      simp [hy0, hterm_zero]
    · let i0 : values := ⟨s y, Finset.mem_filter.2 ⟨s.mem_range_self y, hy0⟩⟩
      have hsum :
          ∑ i : values, (A i).indicator (fun _ ↦ Real.exp (-(a i : ℝ)) - 1) y =
            Real.exp (-(a i0 : ℝ)) - 1 := by
        rw [Finset.sum_eq_single i0]
        · simp [A, a, i0]
        · intro j hj hji
          have hy_not : y ∉ A j := by
            intro hy
            have hsy : s y = j.1 := by
              simpa [A] using hy
            exact hji (Subtype.ext (by simpa [i0] using hsy.symm))
          simp [A, a, hy_not]
        · intro hi0
          exact False.elim (hi0 (Finset.mem_univ i0))
      simpa [a, i0] using hsum
  have hFiniteAll :
      ∀ᵐ ω ∂(P : Measure Ω), ∀ i : values, X ω (A i) < ∞ := by
    rw [ae_all_iff]
    intro i
    exact count_ae_ltTop_of_finite_intensity P ν X hX (hA i) (hA_bdd i) (hA_finite i)
  have hsampleSum :
      ∀ ω,
        ∫⁻ y, (s y : ℝ≥0∞) ∂ X ω =
          ∑ i : values, (a i : ℝ≥0∞) * X ω (A i) := by
    intro ω
    calc
      ∫⁻ y, (s y : ℝ≥0∞) ∂ X ω
          = ∫⁻ y, ∑ i : values, (A i).indicator (fun _ ↦ (a i : ℝ≥0∞)) y ∂ X ω := by
              rw [← hsampleFun]
      _ = ∑ i : values, (a i : ℝ≥0∞) * X ω (A i) := stepLintegral_eq_fintypeSum A a hA
  have hIntensitySum :
      ∑ i : values, (ν (A i)).toReal * (Real.exp (-(a i : ℝ)) - 1) =
        ∫ y : E, (Real.exp (-(s y : ℝ)) - 1) ∂ν := by
    calc
      ∑ i : values, (ν (A i)).toReal * (Real.exp (-(a i : ℝ)) - 1)
          = ∫ y : E,
              ∑ i : values, (A i).indicator (fun _ ↦ Real.exp (-(a i : ℝ)) - 1) y ∂ν := by
                symm
                simpa [mul_comm] using
                  stepIntegral_eq_fintypeSum A (fun i ↦ Real.exp (-(a i : ℝ)) - 1) hA hA_finite
      _ = ∫ y : E, (Real.exp (-(s y : ℝ)) - 1) ∂ν := by
            rw [hcenteredFun]
  have hraw :
      ∫ ω, Real.exp (-∑ i : values, (a i : ℝ) * (X ω (A i)).toReal) ∂(P : Measure Ω) =
        Real.exp (∑ i : values, (ν (A i)).toReal * (Real.exp (-(a i : ℝ)) - 1)) := by
    -- apply the finite-cell Laplace identity to the finitely many nonzero fibers.
    simpa [A, a] using
      ProbabilityTheory.disjointBoundedStepLaplaceTransform P ν X hX
        A a hA hA_bdd hA_finite hdisj
  calc
    ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (s y : ENNReal) ∂ X ω) ∂(P : Measure Ω)
        = ∫ ω, Real.exp (-∑ i : values, (a i : ℝ) * (X ω (A i)).toReal) ∂(P : Measure Ω) := by
            refine integral_congr_ae ?_
            filter_upwards [hFiniteAll] with ω hω
            have hsum_ne_top :
                (∑ i : values, (a i : ℝ≥0∞) * X ω (A i)) ≠ ∞ := by
              exact (ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.mul_lt_top (by simp [a]) (hω i)).ne
            have hsum_toReal :
                (∑ i : values, (a i : ℝ≥0∞) * X ω (A i)).toReal =
                  ∑ i : values, (a i : ℝ) * (X ω (A i)).toReal := by
              rw [ENNReal.toReal_sum]
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [ENNReal.toReal_mul]
                simp [a]
              · intro i _
                exact (ENNReal.mul_lt_top (by simp [a]) (hω i)).ne
            rw [hsampleSum ω, PoissonPointProcess.expNeg, ite_eq_right hsum_ne_top, hsum_toReal]
    _ = Real.exp (∑ i : values, (ν (A i)).toReal * (Real.exp (-(a i : ℝ)) - 1)) := hraw
    _ = Real.exp (∫ y : E, (Real.exp (-(s y : ℝ)) - 1) ∂ν) := by
          rw [hIntensitySum]

/-- The standard cutoff `y ↦ if y ≤ n then min (g y) n else 0`
has bounded support inside `[0, n]`. -/
private def truncationKernel (g : NNReal → NNReal) (n : ℕ) (y : NNReal) : NNReal :=
  if y ≤ n then min (g y) n else 0

/-- The cutoff kernels increase pointwise with the truncation level. -/
private lemma truncationKernel_mono
    (g : NNReal → NNReal) {n m : ℕ} (hnm : n ≤ m) (y : NNReal) :
    truncationKernel g n y ≤ truncationKernel g m y := by
  by_cases hyn : y ≤ n
  · have hnm' : (n : NNReal) ≤ m := by
      exact_mod_cast hnm
    have hym : y ≤ m := le_trans hyn hnm'
    simpa [truncationKernel, hyn, hym] using min_le_min_left (g y) hnm'
  · by_cases hym : y ≤ m
    · simp [truncationKernel, hyn, hym]
    · simp [truncationKernel, hyn, hym]

/-- Every fixed point is eventually unchanged by the truncation
kernel. -/
private lemma iSup_truncationKernel_eq
    (g : NNReal → NNReal) (y : NNReal) :
    (⨆ n : ℕ, (truncationKernel g n y : ℝ≥0∞)) = g y := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    by_cases hyn : y ≤ n
    · simp [truncationKernel, hyn]
    · simp [truncationKernel, hyn]
  · rcases exists_nat_gt (max (y : ℝ) (g y : ℝ)) with ⟨n, hn⟩
    have hy_le : y ≤ n := by
      exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
    have hg_le : g y ≤ n := by
      exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)
    refine le_iSup_of_le n ?_
    simp [truncationKernel, hy_le, min_eq_left hg_le]

/-- The standard cutoff has bounded support inside the closed ball
`[0, n]`. -/
private lemma truncationSupport_isBounded
    (g : NNReal → NNReal) (n : ℕ) :
    Bornology.IsBounded (Function.support (truncationKernel g n)) := by
  have hsubset :
      Function.support (truncationKernel g n) ⊆ Metric.closedBall (0 : NNReal) n := by
    intro y hy
    have hy_le : y ≤ n := by
      by_cases hyn : y ≤ n
      · exact hyn
      · exfalso
        exact hy (by simp [truncationKernel, hyn])
    -- outside the radius-`n` ball the cutoff vanishes identically.
    rw [Metric.mem_closedBall, NNReal.dist_eq]
    change |(y : ℝ) - 0| ≤ ((n : NNReal) : ℝ)
    rw [sub_zero, abs_of_nonneg (show 0 ≤ (y : ℝ) from y.2), NNReal.coe_le_coe]
    exact hy_le
  exact Metric.isBounded_closedBall.subset hsubset

/-- A bounded-support `ℝ≥0∞`-valued kernel dominated by `1` has finite
integral under any locally finite measure on `NNReal`. -/
private lemma lintegral_ltTop_of_support_bounded_le_one
    {ν : Measure NNReal} [IsLocallyFiniteMeasure ν] {h : NNReal → ℝ≥0∞}
    (hsupport_bdd : Bornology.IsBounded (Function.support h))
    (h_le_one : ∀ y, h y ≤ 1) :
    ∫⁻ y, h y ∂ν < ∞ := by
  rcases hsupport_bdd.subset_closedBall (0 : NNReal) with ⟨r, hr⟩
  have hpoint :
      ∀ y,
        h y ≤ Set.indicator (Metric.closedBall (0 : NNReal) r) (fun _ ↦ (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : NNReal) r
    · simpa [hy] using h_le_one y
    · have hy_not_support : y ∉ Function.support h := by
        intro hy_support
        exact hy (hr hy_support)
      have hh0 : h y = 0 := by
        simpa [Function.mem_support] using hy_not_support
      simp [hy, hh0]
  calc
    ∫⁻ y, h y ∂ν
        ≤ ∫⁻ y,
            Set.indicator (Metric.closedBall (0 : NNReal) r) (fun _ ↦ (1 : ℝ≥0∞)) y ∂ν := by
              exact MeasureTheory.lintegral_mono hpoint
    _ = ν (Metric.closedBall (0 : NNReal) r) := by
          rw [MeasureTheory.lintegral_indicator_const (Metric.isClosed_closedBall.measurableSet)]
          simp
    _ < ∞ := by
          exact Metric.isBounded_closedBall.measure_lt_top

/-- The Poisson exponent kernel vanishes whenever the underlying
nonnegative kernel vanishes. -/
private lemma support_poissonLaplaceKernel_subset_support
    {E : Type*} {g : E → ℝ≥0∞} :
    Function.support
        (fun y : E ↦
          (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y))) ⊆
      Function.support g := by
  intro y hy
  by_contra hgy
  have hg0 : g y = 0 := by
    simpa [Function.mem_support] using hgy
  have hkernel0 :
      (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y)) = 0 := by
    simp [hg0, PoissonPointProcess.expNeg]
  exact hy hkernel0

/-- On finite `ℝ≥0∞` inputs, the Poisson exponent kernel is the
`ENNReal` lift of the real Bernstein kernel. -/
private lemma poissonLaplaceKernel_eq_ofReal_of_neTop
    {z : ℝ≥0∞} (hz : z ≠ ∞) :
    (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg z) =
      ENNReal.ofReal (1 - Real.exp (-z.toReal)) := by
  have hExpNonneg : 0 ≤ Real.exp (-z.toReal) := Real.exp_nonneg _
  -- once the `ENNReal` argument is finite, this is just `ofReal_sub`.
  simp [PoissonPointProcess.expNeg, hz, ENNReal.ofReal_sub, hExpNonneg]

/-- The Poisson exponent kernel is monotone on finite
`ℝ≥0∞`-arguments. -/
private lemma poissonLaplaceKernel_mono
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hab : a ≤ b) :
    (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg a) ≤
      (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg b) := by
  have htoReal : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb hab
  have hreal : 1 - Real.exp (-a.toReal) ≤ 1 - Real.exp (-b.toReal) := by
    have hExp : Real.exp (-b.toReal) ≤ Real.exp (-a.toReal) := by
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [poissonLaplaceKernel_eq_ofReal_of_neTop ha, poissonLaplaceKernel_eq_ofReal_of_neTop hb]
  exact ENNReal.ofReal_le_ofReal hreal

/-- If a monotone sequence of finite `ℝ≥0∞` values has supremum `a`,
then applying `PoissonPointProcess.expNeg` preserves the limit. -/
private lemma tendsto_ennrealExpNeg_of_monotone_iSup
    {u : ℕ → ℝ≥0∞} (hu_mono : Monotone u) (hu_finite : ∀ n, u n ≠ ∞)
    {a : ℝ≥0∞} (ha : (⨆ n, u n) = a) :
    Filter.Tendsto (fun n : ℕ ↦ PoissonPointProcess.expNeg (u n)) Filter.atTop (nhds (PoissonPointProcess.expNeg a)) := by
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds a) := by
    rw [← ha]
    exact tendsto_atTop_iSup hu_mono
  by_cases ha_top : a = ∞
  · have hcoe_top :
        Filter.Tendsto (fun n : ℕ ↦ (((u n).toNNReal : NNReal) : ℝ≥0∞))
          Filter.atTop (nhds ∞) := by
      have hcoe :
          (fun n : ℕ ↦ (((u n).toNNReal : NNReal) : ℝ≥0∞)) = u := by
        funext n
        exact ENNReal.coe_toNNReal (hu_finite n)
      simpa [ha_top, hcoe] using hu_tendsto
    have htoNN_top : Filter.Tendsto (fun n : ℕ ↦ (u n).toNNReal) Filter.atTop Filter.atTop :=
      (ENNReal.tendsto_coe_nhds_top).1 hcoe_top
    have htoReal_top : Filter.Tendsto (fun n : ℕ ↦ (u n).toReal) Filter.atTop Filter.atTop := by
      have hcoeReal :
          Filter.Tendsto (fun n : ℕ ↦ ((u n).toNNReal : ℝ)) Filter.atTop Filter.atTop :=
        (NNReal.tendsto_coe_atTop).2 htoNN_top
      simpa [ENNReal.coe_toNNReal_eq_toReal] using hcoeReal
    have hExpZero :
        Filter.Tendsto (fun n : ℕ ↦ Real.exp (-((u n).toReal))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp htoReal_top
    have hseq :
        (fun n : ℕ ↦ PoissonPointProcess.expNeg (u n)) = fun n : ℕ ↦ Real.exp (-((u n).toReal)) := by
      funext n
      rw [PoissonPointProcess.expNeg, ite_eq_right (hu_finite n)]
    rw [ha_top, PoissonPointProcess.expNeg]
    simp only [ite_eq_left rfl]
    simpa [hseq] using hExpZero
  · have htoReal :
        Filter.Tendsto (fun n : ℕ ↦ (u n).toReal) Filter.atTop (nhds a.toReal) :=
      (ENNReal.tendsto_toReal ha_top).comp hu_tendsto
    have hExp :
        Filter.Tendsto (fun n : ℕ ↦ Real.exp (-((u n).toReal))) Filter.atTop
          (nhds (Real.exp (-a.toReal))) := by
      have hcont : Continuous (fun r : ℝ ↦ Real.exp (-r)) :=
        Real.continuous_exp.comp continuous_neg
      exact hcont.continuousAt.tendsto.comp htoReal
    have hseq :
        (fun n : ℕ ↦ PoissonPointProcess.expNeg (u n)) = fun n : ℕ ↦ Real.exp (-((u n).toReal)) := by
      funext n
      rw [PoissonPointProcess.expNeg, ite_eq_right (hu_finite n)]
    have hlim : PoissonPointProcess.expNeg a = Real.exp (-a.toReal) := by
      rw [PoissonPointProcess.expNeg, ite_eq_right ha_top]
    rw [hlim]
    simpa [hseq] using hExp

/-- Coercing a nonnegative real-valued kernel to `ℝ≥0∞` preserves its
support. -/
private lemma support_coe_nnreal_ennreal
    (g : NNReal → NNReal) :
    Function.support (fun y : NNReal ↦ (g y : ℝ≥0∞)) = Function.support g := by
  ext y
  simp [Function.mem_support]

/-- The cutoff kernel is measurable whenever the original kernel is
measurable. -/
private lemma measurable_truncationKernel
    {g : NNReal → NNReal} (hg_meas : Measurable g) (n : ℕ) :
    Measurable (truncationKernel g n) := by
  have hmin : Measurable fun y : NNReal ↦ min (g y) n := hg_meas.min measurable_const
  change Measurable (({y : NNReal | y ≤ n}).piecewise (fun y ↦ min (g y) n) (fun _ ↦ 0))
  exact hmin.piecewise (measurableSet_le measurable_id measurable_const) measurable_const

/-- The `ENNReal` simple approximation vanishes wherever the target
function vanishes. -/
private lemma eapprox_eq_zero_of_eq_zero
    {g : NNReal → ℝ≥0∞} (hg_meas : Measurable g) (n : ℕ) {y : NNReal} (hy : g y = 0) :
    (MeasureTheory.SimpleFunc.eapprox g n : MeasureTheory.SimpleFunc NNReal ℝ≥0∞) y = 0 := by
  apply le_antisymm
  · calc
      (MeasureTheory.SimpleFunc.eapprox g n : MeasureTheory.SimpleFunc NNReal ℝ≥0∞) y
          ≤ ⨆ m,
              (MeasureTheory.SimpleFunc.eapprox g m : MeasureTheory.SimpleFunc NNReal ℝ≥0∞) y := by
                exact le_iSup
                  (fun m ↦
                    (MeasureTheory.SimpleFunc.eapprox g m : MeasureTheory.SimpleFunc NNReal ℝ≥0∞) y)
                  n
      _ = 0 := by
            simpa [hy] using MeasureTheory.SimpleFunc.iSup_eapprox_apply hg_meas y
  · exact bot_le

/-- Each simple approximation is supported inside the support of the
target function. -/
private lemma support_eapprox_subset_support
    {g : NNReal → ℝ≥0∞} (hg_meas : Measurable g) (n : ℕ) :
    Function.support (MeasureTheory.SimpleFunc.eapprox g n) ⊆ Function.support g := by
  intro y hy
  by_contra hgy
  have hg0 : g y = 0 := by
    simpa [Function.mem_support] using hgy
  have happrox0 :
      (MeasureTheory.SimpleFunc.eapprox g n : MeasureTheory.SimpleFunc NNReal ℝ≥0∞) y = 0 :=
    eapprox_eq_zero_of_eq_zero hg_meas n hg0
  exact hy happrox0

/-- After converting the finite `ENNReal` simple-approximation values
to `NNReal`, the support still stays inside the original support. -/
private lemma support_eapproxToNNReal_subset_support
    {g : NNReal → ℝ≥0∞} (hg_meas : Measurable g) (n : ℕ) :
    Function.support ((MeasureTheory.SimpleFunc.eapprox g n).map ENNReal.toNNReal) ⊆
      Function.support g := by
  intro y hy
  by_contra hgy
  have hg0 : g y = 0 := by
    simpa [Function.mem_support] using hgy
  have happrox0 :
      (MeasureTheory.SimpleFunc.eapprox g n : MeasureTheory.SimpleFunc NNReal ℝ≥0∞) y = 0 :=
    eapprox_eq_zero_of_eq_zero hg_meas n hg0
  have hmap0 :
      ((MeasureTheory.SimpleFunc.eapprox g n).map ENNReal.toNNReal) y = 0 := by
    rw [MeasureTheory.SimpleFunc.map_apply, happrox0]
    simp
  exact hy hmap0

/-- A uniformly bounded nonnegative integrand supported on a measurable set of finite
mass has finite lower integral. -/
private lemma lintegral_ltTop_of_support_subset
    {E : Type*} [MeasurableSpace E] {ν : Measure E} {B : Set E} {h : E → ℝ≥0∞}
    (hB : MeasurableSet B) (hν : ν B < ∞) (hsupport : Function.support h ⊆ B)
    {c : ℝ≥0∞} (hc : c < ∞) (hbound : ∀ y, h y ≤ c) :
    ∫⁻ y, h y ∂ν < ∞ := by
  classical
  have hle : (∫⁻ y, h y ∂ν) ≤ ∫⁻ y, B.indicator (fun _ ↦ c) y ∂ν := by
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ B
    · simpa [hy] using hbound y
    · have hz : h y = 0 := by
        by_contra hne
        exact hy (hsupport hne)
      simp [hy, hz]
  rw [lintegral_indicator_const hB] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top hc hν)

/-- A bounded-support simple `ℝ≥0∞`-valued kernel with finite values
satisfies the Laplace identity when its support has finite intensity. -/
private lemma simpleFuncLaplaceTransformENNRealFiniteSupport
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [Bornology E]
    (P : ProbabilityMeasure Ω) (ν : Measure E) (X : Ω → Measure E)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    (s : MeasureTheory.SimpleFunc E ℝ≥0∞)
    (hsupport_bdd : Bornology.IsBounded (Function.support s))
    (hsupport_finite : ν (Function.support s) < ∞)
    (hsfinite : ∀ y, s y ≠ ∞) :
    ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, s y ∂ X ω) ∂(P : Measure Ω) =
      PoissonPointProcess.expNeg
        (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s y)) ∂ν) := by
  let sNN : MeasureTheory.SimpleFunc E NNReal := s.map ENNReal.toNNReal
  have hsNN_subset : Function.support sNN ⊆ Function.support s := by
    intro y hy
    by_contra hsy
    have hs0 : s y = 0 := by
      simpa [Function.mem_support] using hsy
    have hsNN0 : sNN y = 0 := by
      rw [MeasureTheory.SimpleFunc.map_apply, hs0]
      simp [sNN]
    exact hy hsNN0
  have hsNN_eq : ∀ y, (sNN y : ℝ≥0∞) = s y := by
    intro y
    rw [MeasureTheory.SimpleFunc.map_apply]
    simpa [sNN] using ENNReal.coe_toNNReal (hsfinite y)
  have hsNN_eq' : ∀ y, s y = (sNN y : ℝ≥0∞) := by
    intro y
    symm
    exact hsNN_eq y
  have hkernel_nonneg :
      0 ≤ᵐ[ν] fun y : E ↦ 1 - Real.exp (-(sNN y : ℝ)) := by
    filter_upwards with y
    have hle : Real.exp (-(sNN y : ℝ)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      nlinarith [(sNN y).2]
    exact sub_nonneg.mpr hle
  have hkernel_meas :
      AEStronglyMeasurable (fun y : E ↦ 1 - Real.exp (-(sNN y : ℝ))) ν := by
    have hmeas : Measurable (fun y : E ↦ 1 - Real.exp (-(sNN y : ℝ))) := by
      fun_prop
    exact hmeas.aestronglyMeasurable
  have hkernel_rewrite :
      ∫⁻ y, ENNReal.ofReal (1 - Real.exp (-(sNN y : ℝ))) ∂ν =
        ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s y)) ∂ν := by
    refine lintegral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
    calc
      ENNReal.ofReal (1 - Real.exp (-(sNN y : ℝ)))
          = ENNReal.ofReal (1 - Real.exp (-(s y).toReal)) := by
              have hs_toReal : (sNN y : ℝ) = (s y).toReal := by
                simpa using congrArg ENNReal.toReal (hsNN_eq y)
              rw [hs_toReal]
      _ = (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s y)) := by
            symm
            exact poissonLaplaceKernel_eq_ofReal_of_neTop (hsfinite y)
  have hkernel_finite :
      ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s y)) ∂ν < ∞ := by
    refine lintegral_ltTop_of_support_subset s.measurableSet_support hsupport_finite
      support_poissonLaplaceKernel_subset_support (c := 1) (by simp) fun _ ↦ tsub_le_self
  have hkernel_integral :
      ∫ y : E, (1 - Real.exp (-(sNN y : ℝ))) ∂ν =
        ENNReal.toReal
          (∫⁻ y, ENNReal.ofReal (1 - Real.exp (-(sNN y : ℝ))) ∂ν) :=
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae hkernel_nonneg hkernel_meas
  have hkernel_finite' :
      ∫⁻ y, ENNReal.ofReal (1 - Real.exp (-(sNN y : ℝ))) ∂ν < ∞ := by
    rw [hkernel_rewrite]
    exact hkernel_finite
  have hkernel_int :
      Integrable (fun y : E ↦ 1 - Real.exp (-(sNN y : ℝ))) ν := by
    exact
      (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hkernel_meas hkernel_nonneg).mp
        hkernel_finite'.ne
  have hcentered_eq :
      ∫ y : E, (Real.exp (-(sNN y : ℝ)) - 1) ∂ν =
        -∫ y : E, (1 - Real.exp (-(sNN y : ℝ))) ∂ν := by
    calc
      ∫ y : E, (Real.exp (-(sNN y : ℝ)) - 1) ∂ν
          = ∫ y : E, -(1 - Real.exp (-(sNN y : ℝ))) ∂ν := by
              refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
              ring
      _ = -∫ y : E, (1 - Real.exp (-(sNN y : ℝ))) ∂ν := by
            simpa using (integral_neg (f := fun y : E ↦ 1 - Real.exp (-(sNN y : ℝ))) (μ := ν))
  calc
    ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, s y ∂ X ω) ∂(P : Measure Ω)
        = ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (sNN y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω) := by
            congr 1
            funext ω
            congr 1
            exact lintegral_congr_ae <| Filter.Eventually.of_forall hsNN_eq'
    _ = Real.exp (∫ y : E, (Real.exp (-(sNN y : ℝ)) - 1) ∂ν) := by
          simpa [sNN] using simpleFuncLaplaceTransformNNReal P ν X hX sNN
            (hsupport_bdd.subset hsNN_subset)
            (lt_of_le_of_lt (measure_mono hsNN_subset) hsupport_finite)
    _ = Real.exp (-∫ y : E, (1 - Real.exp (-(sNN y : ℝ))) ∂ν) := by
          rw [hcentered_eq]
    _ = PoissonPointProcess.expNeg
          (∫⁻ y, ENNReal.ofReal (1 - Real.exp (-(sNN y : ℝ))) ∂ν) := by
            rw [PoissonPointProcess.expNeg, ite_eq_right hkernel_finite'.ne, ← hkernel_integral]
    _ = PoissonPointProcess.expNeg
          (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s y)) ∂ν) := by
            rw [hkernel_rewrite]

/-- A bounded measurable deterministic kernel with bounded support
satisfies the executable one-dimensional Laplace formula. -/
private theorem boundedSupportLaplaceTransformENNReal
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal) (X : Ω → Measure NNReal)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    {g : NNReal → NNReal} (hg_meas : Measurable g)
    (hsupport_bdd : Bornology.IsBounded (Function.support g))
    (R : NNReal) (hbound : ∀ y, g y ≤ R) :
    ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (g y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω) =
      PoissonPointProcess.expNeg
        (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y : ℝ≥0∞)) ∂ν) := by
  let gENN : NNReal → ℝ≥0∞ := fun y ↦ (g y : ℝ≥0∞)
  let s : ℕ → MeasureTheory.SimpleFunc NNReal ℝ≥0∞ := MeasureTheory.SimpleFunc.eapprox gENN
  have hgENN_meas : Measurable gENN := measurable_coe_nnreal_ennreal.comp hg_meas
  have hsFormula :
      ∀ k,
        ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, s k y ∂ X ω) ∂(P : Measure Ω) =
          PoissonPointProcess.expNeg
            (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s k y)) ∂ν) := by
    intro k
    have hsupport : Bornology.IsBounded (Function.support (s k)) := by
      refine hsupport_bdd.subset ?_
      intro y hy
      simpa [gENN, support_coe_nnreal_ennreal g] using
        support_eapprox_subset_support hgENN_meas k hy
    refine simpleFuncLaplaceTransformENNRealFiniteSupport P ν X hX (s k) hsupport ?_ ?_
    · exact @Bornology.IsBounded.measure_lt_top _ _ _ _ ν
        (@isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ ν hX.2.2.1) _ hsupport
    · intro y
      exact (MeasureTheory.SimpleFunc.eapprox_lt_top gENN k y).ne
  rcases hsupport_bdd.subset_closedBall (0 : NNReal) with ⟨r, hr⟩
  let B : Set NNReal := Metric.closedBall (0 : NNReal) r
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hCountBall :
      ∀ᵐ ω ∂(P : Measure Ω), X ω B < ∞ :=
    poissonPointProcess_count_ae_ltTop P ν X hX hB_meas Metric.isBounded_closedBall
  have hg_bound_ball :
      ∀ y, gENN y ≤ Set.indicator B (fun _ ↦ (R : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ B
    · simpa [gENN, B, hy] using
        (show (g y : ℝ≥0∞) ≤ (R : ℝ≥0∞) by exact_mod_cast hbound y)
    · have hy_not_support : y ∉ Function.support g := by
        intro hy_support
        exact hy (hr hy_support)
      have hg0 : g y = 0 := by
        simpa [Function.mem_support] using hy_not_support
      simp [gENN, B, hy, hg0]
  have hs_bound_ball :
      ∀ k y, s k y ≤ Set.indicator B (fun _ ↦ (R : ℝ≥0∞)) y := by
    intro k y
    by_cases hy : y ∈ B
    · have hs_le_g : s k y ≤ gENN y := by
        calc
          s k y ≤ ⨆ m, s m y := le_iSup (fun m ↦ s m y) k
          _ = gENN y := by
                simpa [s, gENN] using MeasureTheory.SimpleFunc.iSup_eapprox_apply hgENN_meas y
      exact hs_le_g.trans (by simpa [B, hy] using hg_bound_ball y)
    · have hy_not_support_g : y ∉ Function.support g := by
        intro hy_support
        exact hy (hr hy_support)
      have hy_not_support_s : y ∉ Function.support (s k) := by
        intro hy_support
        exact hy_not_support_g <| by
          simpa [gENN, support_coe_nnreal_ennreal g] using
            support_eapprox_subset_support hgENN_meas k hy_support
      have hs0 : s k y = 0 := by
        simpa [Function.mem_support] using hy_not_support_s
      simp [B, hy, hs0]
  have hLeft_meas :
      ∀ k,
        AEStronglyMeasurable
          (fun ω ↦ PoissonPointProcess.expNeg (∫⁻ y, s k y ∂ X ω)) (P : Measure Ω) := by
    intro k
    refine (PoissonPointProcess.measurable_expNeg.comp ?_).aestronglyMeasurable
    refine (Measure.measurable_lintegral (s k).measurable).comp ?_
    exact hX.1.measurable
  have hLeft_bound :
      ∀ k,
        ∀ᵐ ω ∂(P : Measure Ω), ‖PoissonPointProcess.expNeg (∫⁻ y, s k y ∂ X ω)‖ ≤ (1 : ℝ) := by
    intro k
    filter_upwards with ω
    have hnonneg : 0 ≤ PoissonPointProcess.expNeg (∫⁻ y, s k y ∂ X ω) := PoissonPointProcess.expNeg_nonneg _
    have hle : PoissonPointProcess.expNeg (∫⁻ y, s k y ∂ X ω) ≤ 1 := PoissonPointProcess.expNeg_le_one _
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have hLeft_lim :
      ∀ᵐ ω ∂(P : Measure Ω),
        Filter.Tendsto (fun k : ℕ ↦ PoissonPointProcess.expNeg (∫⁻ y, s k y ∂ X ω))
          Filter.atTop (nhds (PoissonPointProcess.expNeg (∫⁻ y, gENN y ∂ X ω))) := by
    filter_upwards [hCountBall] with ω hω
    let u : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ y, s k y ∂ X ω
    have hu_mono : Monotone u := by
      intro i j hij
      exact MeasureTheory.lintegral_mono fun y ↦ MeasureTheory.SimpleFunc.monotone_eapprox gENN hij y
    have hu_finite : ∀ k, u k ≠ ∞ := by
      intro k
      have hu_le :
          u k ≤ ∫⁻ y, Set.indicator B (fun _ ↦ (R : ℝ≥0∞)) y ∂ X ω := by
        exact MeasureTheory.lintegral_mono (hs_bound_ball k)
      have hBoundedCell :
          ∫⁻ y, Set.indicator B (fun _ ↦ (R : ℝ≥0∞)) y ∂ X ω = (R : ℝ≥0∞) * X ω B := by
        rw [MeasureTheory.lintegral_indicator_const hB_meas]
      have hBoundedCell_lt :
          ∫⁻ y, Set.indicator B (fun _ ↦ (R : ℝ≥0∞)) y ∂ X ω < ∞ := by
        simpa [hBoundedCell] using ENNReal.mul_lt_top (by simp) hω
      refine (lt_of_le_of_lt ?_ hBoundedCell_lt).ne
      · simpa [u, hBoundedCell] using hu_le
    have hu_iSup : (⨆ k, u k) = ∫⁻ y, gENN y ∂ X ω := by
      calc
        (⨆ k, u k) = ⨆ k, (s k).lintegral (X ω) := by
          congr with k
          simpa [u] using (s k).lintegral_eq_lintegral (X ω)
        _ = ∫⁻ y, gENN y ∂ X ω := (MeasureTheory.lintegral_eq_iSup_eapprox_lintegral hgENN_meas).symm
    simpa [u, gENN] using tendsto_ennrealExpNeg_of_monotone_iSup hu_mono hu_finite hu_iSup
  have hLeft_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦ ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, s k y ∂ X ω) ∂(P : Measure Ω))
        Filter.atTop
        (nhds (∫ ω, PoissonPointProcess.expNeg (∫⁻ y, gENN y ∂ X ω) ∂(P : Measure Ω))) := by
    simpa [gENN] using
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : Ω ↦ (1 : ℝ)) hLeft_meas (integrable_const 1) hLeft_bound hLeft_lim
  let v : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s k y)) ∂ν
  have hv_mono : Monotone v := by
    intro i j hij
    refine MeasureTheory.lintegral_mono fun y ↦ ?_
    exact poissonLaplaceKernel_mono
      (MeasureTheory.SimpleFunc.eapprox_lt_top gENN i y).ne
      (MeasureTheory.SimpleFunc.eapprox_lt_top gENN j y).ne
      (MeasureTheory.SimpleFunc.monotone_eapprox gENN hij y)
  have hv_finite : ∀ k, v k ≠ ∞ := by
    intro k
    have hkernel_support_bdd :
        Bornology.IsBounded
          (Function.support
            (fun y : NNReal ↦
              (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s k y)))) := by
      refine hsupport_bdd.subset ?_
      intro y hy
      exact
        (by
          simpa [gENN, support_coe_nnreal_ennreal g] using
            support_eapprox_subset_support hgENN_meas k
              (support_poissonLaplaceKernel_subset_support hy))
    exact (@lintegral_ltTop_of_support_bounded_le_one ν hX.2.2.1 _ hkernel_support_bdd
      (fun y ↦ tsub_le_self)).ne
  have hv_iSup :
      (⨆ k, v k) =
        ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gENN y)) ∂ν := by
    calc
      (⨆ k, v k)
          =
        ∫⁻ y, ⨆ k, ((1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s k y))) ∂ν := by
              symm
              exact MeasureTheory.lintegral_iSup
                (fun k ↦ by
                  exact measurable_const.sub
                    (ENNReal.measurable_ofReal.comp
                      (PoissonPointProcess.measurable_expNeg.comp (s k).measurable)))
                (fun i j hij y ↦
                  poissonLaplaceKernel_mono
                    (MeasureTheory.SimpleFunc.eapprox_lt_top gENN i y).ne
                    (MeasureTheory.SimpleFunc.eapprox_lt_top gENN j y).ne
                    (MeasureTheory.SimpleFunc.monotone_eapprox gENN hij y))
      _ =
        ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gENN y)) ∂ν := by
          refine MeasureTheory.lintegral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
          let w : ℕ → ℝ≥0∞ := fun k ↦
            (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (s k y))
          have hw_mono : Monotone w := by
            intro i j hij
            exact poissonLaplaceKernel_mono
              (MeasureTheory.SimpleFunc.eapprox_lt_top gENN i y).ne
              (MeasureTheory.SimpleFunc.eapprox_lt_top gENN j y).ne
              (MeasureTheory.SimpleFunc.monotone_eapprox gENN hij y)
          have hgENN_ne_top : gENN y ≠ ∞ := by
            simp [gENN]
          have hw_tendsto :
              Filter.Tendsto w Filter.atTop
                (nhds ((1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gENN y)))) := by
            have hs_tendsto :
                Filter.Tendsto (fun k : ℕ ↦ s k y) Filter.atTop (nhds (gENN y)) := by
              simpa [s, gENN] using MeasureTheory.SimpleFunc.tendsto_eapprox hgENN_meas y
            have hs_toReal_tendsto :
                Filter.Tendsto (fun k : ℕ ↦ (s k y).toReal) Filter.atTop (nhds (g y : ℝ)) := by
              exact (ENNReal.tendsto_toReal hgENN_ne_top).comp hs_tendsto
            have hkernel_tendsto :
                Filter.Tendsto
                  (fun k : ℕ ↦ ENNReal.ofReal (1 - Real.exp (-((s k y).toReal))))
                  Filter.atTop (nhds (ENNReal.ofReal (1 - Real.exp (-(g y : ℝ))))) := by
              have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-r))) :=
                ENNReal.continuous_ofReal.comp
                  (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
              exact hcont.continuousAt.tendsto.comp hs_toReal_tendsto
            have hw_seq :
                (fun k : ℕ ↦ w k) =
                  fun k : ℕ ↦ ENNReal.ofReal (1 - Real.exp (-((s k y).toReal))) := by
              funext k
              simpa [w] using
                (poissonLaplaceKernel_eq_ofReal_of_neTop
                  (MeasureTheory.SimpleFunc.eapprox_lt_top gENN k y).ne)
            have hw_lim :
                (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gENN y)) =
                  ENNReal.ofReal (1 - Real.exp (-(g y : ℝ))) := by
              simpa [gENN] using
                poissonLaplaceKernel_eq_ofReal_of_neTop hgENN_ne_top
            rw [hw_lim]
            simpa [w, hw_seq] using hkernel_tendsto
          exact tendsto_nhds_unique (tendsto_atTop_iSup hw_mono) hw_tendsto
  have hRight_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ PoissonPointProcess.expNeg (v k)) Filter.atTop
        (nhds
          (PoissonPointProcess.expNeg
            (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gENN y)) ∂ν))) := by
    exact tendsto_ennrealExpNeg_of_monotone_iSup hv_mono hv_finite hv_iSup
  have hSeqEq :
      (fun k : ℕ ↦ ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, s k y ∂ X ω) ∂(P : Measure Ω)) =
        (fun k : ℕ ↦ PoissonPointProcess.expNeg (v k)) := by
    funext k
    simpa [v] using hsFormula k
  rw [hSeqEq] at hLeft_tendsto
  exact tendsto_nhds_unique hLeft_tendsto hRight_tendsto

/-- The Laplace functional of a Poisson point process on a locally compact Polish
pseudometric Borel space, evaluated at a measurable extended nonnegative test. The
extended exponential takes the value zero at infinity. -/
theorem PoissonPointProcess.laplaceFunctional
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [LocallyCompactSpace E] [PolishSpace E]
    (P : ProbabilityMeasure Ω) (ν : Measure E) (X : Ω → Measure E)
    (hX : IsPoissonPointProcess ν P X) (g : E → ℝ≥0∞) (hg : Measurable g) :
    ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, g y ∂X ω) ∂(P : Measure Ω) =
      PoissonPointProcess.expNeg
        (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y)) ∂ν) := by
  classical
  let K := CompactExhaustion.choice E
  have hK (n : ℕ) : MeasurableSet (K n) := (K.isCompact n).measurableSet
  have hν (n : ℕ) : ν (K n) < ∞ :=
    @IsCompact.measure_lt_top E _ _ ν
      (@isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure E _ _ ν hX.2.2.1)
      _ (K.isCompact n)
  -- Restrict each finite-valued simple approximation to the matching compact piece.
  let s (n : ℕ) := (SimpleFunc.eapprox g n).restrict (K n)
  have hs (n : ℕ) (y : E) : s n y = (K n).indicator (SimpleFunc.eapprox g n) y :=
    SimpleFunc.restrict_apply _ (hK n) _
  have hsupport (n : ℕ) : Function.support (s n) ⊆ K n := by
    intro y hy
    by_contra hyn
    exact hy (by rw [hs, Set.indicator_of_notMem hyn])
  have hsfinite (n : ℕ) (y : E) : s n y < ∞ := by
    by_cases hy : y ∈ K n
    · rw [hs, Set.indicator_of_mem hy]
      exact SimpleFunc.eapprox_lt_top g n y
    · simp [hs, hy]
  have hsmono : Monotone (fun n ↦ ⇑(s n)) := by
    intro i j hij y
    change s i y ≤ s j y
    by_cases hy : y ∈ K i
    · rw [hs, hs, Set.indicator_of_mem hy, Set.indicator_of_mem (K.subset hij hy)]
      exact SimpleFunc.monotone_eapprox g hij y
    · simp [hs i, hy]
  have hsup (y : E) : (⨆ n, s n y) = g y := by
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      by_cases hy : y ∈ K n
      · rw [hs, Set.indicator_of_mem hy, ← SimpleFunc.iSup_eapprox_apply hg y]
        exact le_iSup (fun k ↦ (SimpleFunc.eapprox g k) y) n
      · simp [hs, hy]
    · obtain ⟨m, hm⟩ := K.exists_mem y
      rw [← SimpleFunc.iSup_eapprox_apply hg y]
      refine iSup_le fun n ↦ le_iSup_of_le (max n m) ?_
      rw [hs, Set.indicator_of_mem (K.subset (le_max_right n m) hm)]
      exact SimpleFunc.monotone_eapprox g (le_max_left n m) y
  have hCount : ∀ᵐ ω ∂(P : Measure Ω), ∀ n, X ω (K n) < ∞ :=
    ae_all_iff.2 fun n ↦ count_ae_ltTop_of_finite_intensity P ν X hX
      (hK n) (K.isCompact n).isBounded (hν n).ne
  let q (t : ℝ≥0∞) : ℝ≥0∞ := 1 - ENNReal.ofReal (PoissonPointProcess.expNeg t)
  have hq_le (t : ℝ≥0∞) : q t ≤ 1 := tsub_le_self
  have hqmeas : Measurable q :=
    (ENNReal.continuous_sub_left (a := 1) (by simp)).measurable.comp
      (ENNReal.continuous_ofReal.measurable.comp PoissonPointProcess.measurable_expNeg)
  have hqmono (y : E) : Monotone (fun n ↦ q (s n y)) :=
    fun i j hij ↦ poissonLaplaceKernel_mono (hsfinite i y).ne (hsfinite j y).ne (hsmono hij y)
  have hqsup (y : E) : (⨆ n, q (s n y)) = q (g y) := by
    have hlim := tendsto_ennrealExpNeg_of_monotone_iSup
      (fun i j hij ↦ hsmono hij y) (fun n ↦ (hsfinite n y).ne) (hsup y)
    have hcont : Continuous (fun r : ℝ ↦ (1 : ℝ≥0∞) - ENNReal.ofReal r) :=
      (ENNReal.continuous_sub_left (a := 1) (by simp)).comp ENNReal.continuous_ofReal
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hqmono y))
      (hcont.continuousAt.tendsto.comp hlim)
  let U (n : ℕ) (ω : Ω) := ∫⁻ y, s n y ∂X ω
  let V (n : ℕ) := ∫⁻ y, q (s n y) ∂ν
  have hLeft : Filter.Tendsto
      (fun n ↦ ∫ ω, PoissonPointProcess.expNeg (U n ω) ∂(P : Measure Ω))
      Filter.atTop (nhds (∫ ω, PoissonPointProcess.expNeg (∫⁻ y, g y ∂X ω) ∂(P : Measure Ω))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : Ω ↦ (1 : ℝ)) (fun n ↦ ?_) (integrable_const 1) (fun n ↦ ?_) ?_
    · exact (PoissonPointProcess.measurable_expNeg.comp
        ((Measure.measurable_lintegral (s n).measurable).comp hX.1.measurable)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (PoissonPointProcess.expNeg_nonneg _)]
        exact PoissonPointProcess.expNeg_le_one _
    · filter_upwards [hCount] with ω hω
      refine tendsto_ennrealExpNeg_of_monotone_iSup
        (fun i j hij ↦ lintegral_mono (hsmono hij)) (fun n ↦ ?_) ?_
      · let c := (s n).range.sup id
        have hc : c < ∞ := (Finset.sup_lt_iff (by simp)).2 fun t ht ↦ by
          obtain ⟨y, rfl⟩ := SimpleFunc.mem_range.mp ht
          exact hsfinite n y
        exact (lintegral_ltTop_of_support_subset (hK n) (hω n) (hsupport n) hc
          (fun y ↦ Finset.le_sup (f := id) ((s n).mem_range_self y))).ne
      · change (⨆ n, ∫⁻ y, s n y ∂X ω) = _
        rw [← lintegral_iSup (f := fun n y ↦ s n y)
          (fun n ↦ (s n).measurable) hsmono]
        simp only [hsup]
  have hRight : Filter.Tendsto (fun n ↦ PoissonPointProcess.expNeg (V n))
      Filter.atTop (nhds (PoissonPointProcess.expNeg (∫⁻ y, q (g y) ∂ν))) := by
    refine tendsto_ennrealExpNeg_of_monotone_iSup
      (fun i j hij ↦ lintegral_mono fun y ↦ hqmono y hij) (fun n ↦ ?_) ?_
    · exact (lintegral_ltTop_of_support_subset (hK n) (hν n)
        (support_poissonLaplaceKernel_subset_support.trans (hsupport n))
        (c := 1) (by simp) (fun y ↦ hq_le (s n y))).ne
    · change (⨆ n, ∫⁻ y, q (s n y) ∂ν) = _
      rw [← lintegral_iSup (f := fun n y ↦ q (s n y))
        (fun n ↦ hqmeas.comp (s n).measurable)
        (fun i j hij y ↦ hqmono y hij)]
      simp only [hqsup]
  have hSeq : (fun n ↦ ∫ ω, PoissonPointProcess.expNeg (U n ω) ∂(P : Measure Ω)) =
      (fun n ↦ PoissonPointProcess.expNeg (V n)) := by
    funext n
    exact simpleFuncLaplaceTransformENNRealFiniteSupport P ν X hX (s n)
      ((K.isCompact n).isBounded.subset (hsupport n))
      ((measure_mono (hsupport n)).trans_lt (hν n)) (fun y ↦ (hsfinite n y).ne)
  rw [hSeq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

/-- The Laplace functional of a Poisson point process on the nonnegative half-line, evaluated
at any measurable nonnegative kernel. The extended exponential vanishes at infinity. -/
theorem PoissonPointProcess.laplaceFunctional_nnreal
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal) (X : Ω → Measure NNReal)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X)
    {g : NNReal → NNReal} (hg_meas : Measurable g) :
    ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (g y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω) =
      PoissonPointProcess.expNeg
        (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y : ℝ≥0∞)) ∂ν) := by
  let gCut : ℕ → NNReal → NNReal := fun n y ↦ truncationKernel g n y
  have hgCut_meas : ∀ n, Measurable (gCut n) := by
    intro n
    simpa [gCut] using measurable_truncationKernel hg_meas n
  have hCutFormula :
      ∀ n,
        ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω) =
          PoissonPointProcess.expNeg
            (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gCut n y : ℝ≥0∞)) ∂ν) := by
    intro n
    refine boundedSupportLaplaceTransformENNReal P ν X hX (hgCut_meas n)
      (truncationSupport_isBounded g n) n ?_
    intro y
    by_cases hyn : y ≤ n
    · simp [gCut, truncationKernel, hyn]
    · simp [gCut, truncationKernel, hyn]
  have hCountAll :
      ∀ᵐ ω ∂(P : Measure Ω), ∀ n : ℕ, X ω (Metric.closedBall (0 : NNReal) n) < ∞ := by
    rw [ae_all_iff]
    intro n
    exact poissonPointProcess_count_ae_ltTop P ν X hX
      (Metric.isClosed_closedBall.measurableSet) Metric.isBounded_closedBall
  have hLeft_meas :
      ∀ n,
        AEStronglyMeasurable
          (fun ω ↦ PoissonPointProcess.expNeg (∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω)) (P : Measure Ω) := by
    intro n
    refine (PoissonPointProcess.measurable_expNeg.comp ?_).aestronglyMeasurable
    refine (Measure.measurable_lintegral
      (measurable_coe_nnreal_ennreal.comp (hgCut_meas n))).comp ?_
    exact hX.1.measurable
  have hLeft_bound :
      ∀ n,
        ∀ᵐ ω ∂(P : Measure Ω),
          ‖PoissonPointProcess.expNeg (∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω)‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards with ω
    have hnonneg : 0 ≤ PoissonPointProcess.expNeg (∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω) := PoissonPointProcess.expNeg_nonneg _
    have hle : PoissonPointProcess.expNeg (∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω) ≤ 1 := PoissonPointProcess.expNeg_le_one _
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have hLeft_lim :
      ∀ᵐ ω ∂(P : Measure Ω),
        Filter.Tendsto
          (fun n : ℕ ↦ PoissonPointProcess.expNeg (∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω))
          Filter.atTop (nhds (PoissonPointProcess.expNeg (∫⁻ y, (g y : ℝ≥0∞) ∂ X ω))) := by
    filter_upwards [hCountAll] with ω hω
    let u : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω
    have hu_mono : Monotone u := by
      intro i j hij
      exact MeasureTheory.lintegral_mono fun y ↦ by
        have hmono : gCut i y ≤ gCut j y := by
          simpa [gCut] using truncationKernel_mono g hij y
        simpa using
          (show ((gCut i y : NNReal) : ℝ≥0∞) ≤ ((gCut j y : NNReal) : ℝ≥0∞) by
            exact_mod_cast hmono)
    have hu_finite : ∀ n, u n ≠ ∞ := by
      intro n
      have hu_le :
          u n ≤ ∫⁻ y,
            Set.indicator (Metric.closedBall (0 : NNReal) n) (fun _ ↦ (n : ℝ≥0∞)) y ∂ X ω := by
        refine MeasureTheory.lintegral_mono fun y ↦ ?_
        have hball : y ∈ Metric.closedBall (0 : NNReal) n ↔ y ≤ n := by
          rw [Metric.mem_closedBall, NNReal.dist_eq]
          change |(y : ℝ) - 0| ≤ ((n : NNReal) : ℝ) ↔ y ≤ n
          rw [sub_zero, abs_of_nonneg (show 0 ≤ (y : ℝ) from y.2), NNReal.coe_le_coe]
        by_cases hy_le : y ≤ n
        · simp [gCut, truncationKernel, hy_le, hball.mpr hy_le]
        · simp [gCut, truncationKernel, hy_le, fun h ↦ hy_le (hball.mp h)]
      have hCell :
          ∫⁻ y,
              Set.indicator (Metric.closedBall (0 : NNReal) n) (fun _ ↦ (n : ℝ≥0∞)) y ∂ X ω =
            (n : ℝ≥0∞) * X ω (Metric.closedBall (0 : NNReal) n) := by
        rw [MeasureTheory.lintegral_indicator_const (Metric.isClosed_closedBall.measurableSet)]
      have hCell_lt :
          ∫⁻ y,
              Set.indicator (Metric.closedBall (0 : NNReal) n) (fun _ ↦ (n : ℝ≥0∞)) y ∂ X ω < ∞ := by
        simpa [hCell] using ENNReal.mul_lt_top (by simp) (hω n)
      refine (lt_of_le_of_lt ?_ hCell_lt).ne
      · simpa [u, hCell] using hu_le
    have hu_iSup : (⨆ n, u n) = ∫⁻ y, (g y : ℝ≥0∞) ∂ X ω := by
      calc
        (⨆ n, u n) = ∫⁻ y, ⨆ n, (gCut n y : ℝ≥0∞) ∂ X ω := by
          symm
          exact MeasureTheory.lintegral_iSup
            (fun n ↦ measurable_coe_nnreal_ennreal.comp (hgCut_meas n))
            (fun i j hij y ↦ by
              have hmono : gCut i y ≤ gCut j y := by
                simpa [gCut] using truncationKernel_mono g hij y
              simpa using
                (show ((gCut i y : NNReal) : ℝ≥0∞) ≤ ((gCut j y : NNReal) : ℝ≥0∞) by
                  exact_mod_cast hmono))
        _ = ∫⁻ y, (g y : ℝ≥0∞) ∂ X ω := by
          refine MeasureTheory.lintegral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
          simpa [gCut] using iSup_truncationKernel_eq g y
    simpa [u] using tendsto_ennrealExpNeg_of_monotone_iSup hu_mono hu_finite hu_iSup
  have hLeft_tendsto :
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω))
        Filter.atTop
        (nhds (∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (g y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω))) := by
    simpa [gCut] using
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : Ω ↦ (1 : ℝ)) hLeft_meas (integrable_const 1) hLeft_bound hLeft_lim
  let v : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gCut n y : ℝ≥0∞)) ∂ν
  have hv_mono : Monotone v := by
    intro i j hij
    refine MeasureTheory.lintegral_mono fun y ↦ ?_
    have hmono : gCut i y ≤ gCut j y := by
      simpa [gCut] using truncationKernel_mono g hij y
    exact poissonLaplaceKernel_mono (by simp) (by simp) <| by
      simpa using
        (show ((gCut i y : NNReal) : ℝ≥0∞) ≤ ((gCut j y : NNReal) : ℝ≥0∞) by
          exact_mod_cast hmono)
  have hv_finite : ∀ n, v n ≠ ∞ := by
    intro n
    have hkernel_support_bdd :
        Bornology.IsBounded
          (Function.support
            (fun y : NNReal ↦
              (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gCut n y : ℝ≥0∞)))) := by
      refine (truncationSupport_isBounded g n).subset ?_
      intro y hy
      simpa [gCut, support_coe_nnreal_ennreal (truncationKernel g n)] using
        support_poissonLaplaceKernel_subset_support hy
    exact (@lintegral_ltTop_of_support_bounded_le_one ν hX.2.2.1 _ hkernel_support_bdd
      (fun y ↦ tsub_le_self)).ne
  have hv_iSup :
      (⨆ n, v n) =
        ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y : ℝ≥0∞)) ∂ν := by
    calc
      (⨆ n, v n)
          =
        ∫⁻ y, ⨆ n, ((1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (gCut n y : ℝ≥0∞))) ∂ν := by
              symm
              exact MeasureTheory.lintegral_iSup
                (fun n ↦ by
                  exact measurable_const.sub
                    (ENNReal.measurable_ofReal.comp
                      (PoissonPointProcess.measurable_expNeg.comp
                        (measurable_coe_nnreal_ennreal.comp (hgCut_meas n)))))
                (fun i j hij y ↦ by
                  have hmono : gCut i y ≤ gCut j y := by
                    simpa [gCut] using truncationKernel_mono g hij y
                  exact poissonLaplaceKernel_mono (by simp) (by simp) <| by
                    simpa using
                      (show ((gCut i y : NNReal) : ℝ≥0∞) ≤ ((gCut j y : NNReal) : ℝ≥0∞) by
                        exact_mod_cast hmono))
      _ =
        ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y : ℝ≥0∞)) ∂ν := by
          refine MeasureTheory.lintegral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
          refine le_antisymm ?_ ?_
          · exact iSup_le fun n ↦ by
              have hle : gCut n y ≤ g y := by
                simpa [gCut] using
                  (show truncationKernel g n y ≤ g y by
                    by_cases hyn : y ≤ n
                    · simp [truncationKernel, hyn]
                    · simp [truncationKernel, hyn])
              exact poissonLaplaceKernel_mono (by simp) (by simp) <| by
                simpa using
                  (show ((gCut n y : NNReal) : ℝ≥0∞) ≤ (g y : ℝ≥0∞) by
                    exact_mod_cast hle)
          · rcases exists_nat_gt (max (y : ℝ) (g y : ℝ)) with ⟨n, hn⟩
            have hy_le : y ≤ n := by
              exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
            have hg_le : g y ≤ n := by
              exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)
            refine le_iSup_of_le n ?_
            simp [gCut, truncationKernel, hy_le, min_eq_left hg_le]
  have hRight_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ PoissonPointProcess.expNeg (v n)) Filter.atTop
        (nhds
          (PoissonPointProcess.expNeg
            (∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (g y : ℝ≥0∞)) ∂ν))) := by
    exact tendsto_ennrealExpNeg_of_monotone_iSup hv_mono hv_finite hv_iSup
  have hSeqEq :
      (fun n : ℕ ↦
          ∫ ω, PoissonPointProcess.expNeg (∫⁻ y, (gCut n y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω)) =
        (fun n : ℕ ↦ PoissonPointProcess.expNeg (v n)) := by
    funext n
    simpa [v] using hCutFormula n
  rw [hSeqEq] at hLeft_tendsto
  exact tendsto_nhds_unique hLeft_tendsto hRight_tendsto

/-- The Poisson Laplace transform on `NNReal` for the linear test
function `x ↦ u * x`. -/
theorem PoissonPointProcess.linearLaplaceFunctional_nnreal
    (P : ProbabilityMeasure Ω) (ν : Measure NNReal) (X : Ω → Measure NNReal)
    (hX : ProbabilityTheory.IsPoissonPointProcess ν P X) (u : ℝ) (hu : 0 ≤ u) :
    ∫ ω, PoissonPointProcess.expNeg (∫⁻ x, ENNReal.ofReal u * x ∂ X ω) ∂(P : Measure Ω) =
      PoissonPointProcess.expNeg
        (∫⁻ x, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (ENNReal.ofReal u * x)) ∂ν) := by
  let c : NNReal := ⟨u, hu⟩
  let scaledKernel : NNReal → NNReal := fun x ↦ c * x
  have hscaledKernel_meas : Measurable scaledKernel := by
    exact measurable_const.mul measurable_id
  have hc : ((c : NNReal) : ℝ≥0∞) = ENNReal.ofReal u := by
    exact ENNReal.coe_nnreal_eq c
  -- specialize the deterministic Laplace bridge to the linear kernel `x ↦ u * x`.
  convert
    (PoissonPointProcess.laplaceFunctional_nnreal
      (P := P) (ν := ν) (X := X) hX (g := scaledKernel) hscaledKernel_meas) using 1
  · congr 1
    ext ω
    congr 1
    refine lintegral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
    simp [scaledKernel, hc]
  · congr 1
    refine lintegral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
    simp [scaledKernel, hc]

/-- For a Poisson point process on `NNReal` with intensity `ν`, finiteness of the point
integral with positive probability, almost sure finiteness, and integrability of
`x ↦ min 1 x` against `ν` are equivalent. -/
theorem PoissonPointProcess.pointIntegral_finite_tfae
    {P : ProbabilityMeasure Ω} {ν : Measure NNReal} {X : Ω → Measure NNReal}
    (hX : IsPoissonPointProcess ν P X) :
    List.TFAE
      [ 0 < (P : Measure Ω) {ω | PoissonPointProcess.pointIntegral X ω < ∞}
      , (P : Measure Ω) {ω | PoissonPointProcess.pointIntegral X ω < ∞} = 1
      , Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) ν
      ] :=
by
  let Y : Ω → ℝ≥0∞ := PoissonPointProcess.pointIntegral X
  let A : Set Ω := {ω | Y ω < ∞}
  let laplaceEvent : Ω → ℝ := Set.indicator A fun ω ↦ Real.exp (-(Y ω).toReal)
  let idNNReal : NonnegativeMeasurableFunction NNReal :=
    ⟨fun x ↦ (x : ℝ≥0∞), measurable_coe_nnreal_ennreal⟩
  let exponent : ℝ≥0∞ :=
    ∫⁻ x, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg ((idNNReal x : ℝ≥0∞))) ∂ν
  have hPPP : ProbabilityTheory.IsPoissonPointProcess ν P X := by
    simpa [IsPoissonPointProcess] using hX
  have hY_meas : Measurable Y := PoissonPointProcess.measurable_pointIntegral hX
  have hA_meas : MeasurableSet A := measurableSet_lt hY_meas measurable_const
  have hlaplaceEvent_eq :
      (fun ω ↦ PoissonPointProcess.expNeg (Y ω)) = laplaceEvent := by
    funext ω
    by_cases hω : Y ω = ∞
    · have hω' : ω ∉ A := by simpa [A, Y] using hω
      simp [laplaceEvent, A, hω, hω', PoissonPointProcess.expNeg_top]
    · have hω' : ω ∈ A := by
        simpa [A, Y, lt_top_iff_ne_top] using hω
      simp [laplaceEvent, A, hω', PoissonPointProcess.expNeg, hω]
  have hlaplaceEvent_nonneg : ∀ ω, 0 ≤ laplaceEvent ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp [laplaceEvent, hω, Real.exp_pos]
      exact le_of_lt (Real.exp_pos _)
    · simp [laplaceEvent, hω]
  have hlaplaceEvent_meas : AEStronglyMeasurable laplaceEvent (P : Measure Ω) := by
    have hcore : Measurable (fun ω ↦ Real.exp (-(Y ω).toReal)) := by
      have htoReal : Measurable (fun ω ↦ (Y ω).toReal) :=
        ENNReal.measurable_toReal.comp hY_meas
      fun_prop
    exact (hcore.stronglyMeasurable.indicator hA_meas).aestronglyMeasurable
  have hlaplaceEvent_integrable : Integrable laplaceEvent (P : Measure Ω) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hlaplaceEvent_meas ?_
    filter_upwards with ω
    by_cases hω : ω ∈ A
    · have hle : Real.exp (-(Y ω).toReal) ≤ 1 := by
        have htoReal_nonneg : 0 ≤ (Y ω).toReal := ENNReal.toReal_nonneg
        exact Real.exp_le_one_iff.mpr (by linarith)
      simp [laplaceEvent, hω, abs_of_nonneg (hlaplaceEvent_nonneg ω), hle]
    · simp [laplaceEvent, hω]
  have hsupport :
      Function.support laplaceEvent = A := by
    ext ω
    by_cases hω : ω ∈ A
    · simp [laplaceEvent, hω, Real.exp_pos]
    · simp [laplaceEvent, hω]
  have hleft_pos :
      0 < ∫ ω, PoissonPointProcess.expNeg (Y ω) ∂(P : Measure Ω) ↔ 0 < (P : Measure Ω) A := by
    rw [hlaplaceEvent_eq, MeasureTheory.integral_pos_iff_support_of_nonneg
      hlaplaceEvent_nonneg hlaplaceEvent_integrable, hsupport]
  have hLaplaceOne :
      ∫ ω, PoissonPointProcess.expNeg (Y ω) ∂(P : Measure Ω) = PoissonPointProcess.expNeg exponent := by
    -- specialize the executable Laplace bridge to the identity kernel.
    simpa [Y, exponent, idNNReal, PoissonPointProcess.pointIntegral_def] using
      PoissonPointProcess.linearLaplaceFunctional_nnreal P ν X hPPP 1 (by positivity)
  have hexponent_eq :
      exponent = ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(x : ℝ))) ∂ν := by
    -- on finite `NNReal` inputs, the exponent kernel is exactly `ofReal (1-e^{-x})`.
    refine lintegral_congr_ae ?_
    filter_upwards with x
    simpa [exponent, idNNReal] using poissonLaplaceKernel_eq_ofReal x
  have hkernel_nonneg :
      0 ≤ᵐ[ν] fun x : NNReal ↦ 1 - Real.exp (-(x : ℝ)) :=
    Filter.Eventually.of_forall fun x ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simpa using x.2))
  have hkernel_meas :
      AEStronglyMeasurable (fun x : NNReal ↦ 1 - Real.exp (-(x : ℝ))) ν := by
    have hmeas : Measurable (fun x : NNReal ↦ 1 - Real.exp (-(x : ℝ))) := by
      fun_prop
    exact hmeas.aestronglyMeasurable
  have hright_pos :
      0 < PoissonPointProcess.expNeg exponent ↔
        Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) ν := by
    have hexponent_finite :
        exponent ≠ ∞ ↔ Integrable (fun x : NNReal ↦ 1 - Real.exp (-(x : ℝ))) ν := by
      rw [hexponent_eq]
      exact MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hkernel_meas hkernel_nonneg
    have hExpPos : 0 < PoissonPointProcess.expNeg exponent ↔ exponent ≠ ∞ := by
      by_cases htop : exponent = ∞
      · simp [PoissonPointProcess.expNeg, htop]
      · simp [PoissonPointProcess.expNeg, htop, Real.exp_pos]
    exact hExpPos.trans <| hexponent_finite.trans (poissonLaplaceKernel_integrable_iff ν)
  tfae_have 1 → 3 := by
    -- positive finiteness probability makes the Laplace expectation positive.
    intro hPos
    exact hright_pos.mp <| by
      rw [← hLaplaceOne]
      exact hleft_pos.mpr hPos
  tfae_have 2 → 1 := by
    intro hAlmostSure
    rw [hAlmostSure]
    positivity
  tfae_have 3 → 1 := by
    -- the same `u = 1` Laplace identity runs in reverse.
    intro hInt
    exact hleft_pos.mp <| by
      rw [hLaplaceOne]
      exact hright_pos.mpr hInt
  tfae_have 3 → 2 := by
    intro hInt
    let scaledId : ℕ → NonnegativeMeasurableFunction NNReal := fun n ↦
      ⟨fun x ↦ ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * x,
        measurable_const.mul measurable_coe_nnreal_ennreal⟩
    let scaledExponent : ℕ → ℝ≥0∞ := fun n ↦
      ∫⁻ x, (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (scaledId n x)) ∂ν
    have hs_nonneg : ∀ n, 0 ≤ PoissonPointProcess.invSuccScale n := by
      intro n
      have hn : 0 ≤ (n : ℝ) + 1 := by positivity
      simpa [PoissonPointProcess.invSuccScale] using one_div_nonneg.mpr hn
    have hs_le_one : ∀ n, PoissonPointProcess.invSuccScale n ≤ 1 := by
      intro n
      have hn : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
      have hn' : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      simpa [PoissonPointProcess.invSuccScale] using inv_le_one_of_one_le₀ hn'
    have hkernel_meas :
        ∀ n, AEStronglyMeasurable
          (fun x : NNReal ↦ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ν := by
      intro n
      have hmeas : Measurable (fun x : NNReal ↦ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) := by
        fun_prop
      exact hmeas.aestronglyMeasurable
    have hkernel_nonneg :
        ∀ n, 0 ≤ᵐ[ν] fun x : NNReal ↦ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ))) := by
      intro n
      filter_upwards with x
      have harg_nonneg : 0 ≤ PoissonPointProcess.invSuccScale n * (x : ℝ) := by
        nlinarith [hs_nonneg n, x.2]
      have hle : Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ))) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        linarith
      exact sub_nonneg.mpr hle
    have hkernel_int :
        ∀ n, Integrable (fun x : NNReal ↦ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ν := by
      intro n
      refine Integrable.mono' hInt (hkernel_meas n) ?_
      filter_upwards with x
      have hnonneg : 0 ≤ 1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ))) := by
        have harg_nonneg : 0 ≤ PoissonPointProcess.invSuccScale n * (x : ℝ) := by
          nlinarith [hs_nonneg n, x.2]
        have hle : Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ))) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          linarith
        exact sub_nonneg.mpr hle
      have hle :
          1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ))) ≤ min (1 : ℝ) (x : ℝ) :=
        PoissonPointProcess.one_sub_exp_neg_mul_le_min (PoissonPointProcess.invSuccScale n) (hs_le_one n) x
      simpa [Real.norm_of_nonneg hnonneg] using hle
    have hscaledExponent_eq :
        ∀ n,
          scaledExponent n =
            ENNReal.ofReal
              (∫ x : NNReal, (1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ∂ν) := by
      intro n
      calc
        scaledExponent n
            = ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ∂ν := by
                refine lintegral_congr_ae ?_
                filter_upwards with x
                simpa [scaledExponent, scaledId, ENNReal.ofReal_mul, hs_nonneg n] using
                  PoissonPointProcess.laplaceKernel_scale_eq_ofReal (PoissonPointProcess.invSuccScale n) (hs_nonneg n) x
        _ = ENNReal.ofReal
              (∫ x : NNReal, (1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ∂ν) := by
              symm
              exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
                (hkernel_int n) (hkernel_nonneg n)
    have hLeft :
        Filter.Tendsto
          (fun n : ℕ ↦ ∫ ω, PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y ω) ∂
            (P : Measure Ω))
          Filter.atTop (nhds ((P : Measure Ω) A).toReal) :=
      PoissonPointProcess.tendsto_integral_expNeg_invSucc (μ := (P : Measure Ω)) hY_meas
    have hRight :
        Filter.Tendsto (fun n : ℕ ↦ PoissonPointProcess.expNeg (scaledExponent n)) Filter.atTop (nhds 1) := by
      have hrewrite :
          (fun n : ℕ ↦ PoissonPointProcess.expNeg (scaledExponent n)) =
            (fun n : ℕ ↦
              Real.exp
                (-(∫ x : NNReal, (1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ∂ν))) := by
        funext n
        have hIntegral_nonneg :
            0 ≤ ∫ x : NNReal, (1 - Real.exp (-(PoissonPointProcess.invSuccScale n * (x : ℝ)))) ∂ν :=
          integral_nonneg_of_ae (hkernel_nonneg n)
        rw [hscaledExponent_eq n, PoissonPointProcess.expNeg]
        simp [hIntegral_nonneg]
      rw [hrewrite]
      have hcont : Continuous (fun r : ℝ ↦ Real.exp (-r)) :=
        Real.continuous_exp.comp continuous_neg
      simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp
        (PoissonPointProcess.tendsto_integral_one_sub_exp_neg_invSucc ν hInt)
    have hLaplaceScaled :
        ∀ n,
          ∫ ω, PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y ω) ∂(P : Measure Ω) =
            PoissonPointProcess.expNeg (scaledExponent n) := by
      intro n
      -- apply the linear-kernel Laplace theorem at scale `s_n = (n + 1)⁻¹`.
      have hlintegral :
          (fun ω ↦ ∫⁻ x, scaledId n x ∂ X ω) =
            (fun ω ↦ ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y ω) := by
        funext ω
        simpa [scaledId, Y, PoissonPointProcess.pointIntegral_def] using
          (lintegral_const_mul' (μ := X ω) (ENNReal.ofReal (PoissonPointProcess.invSuccScale n))
            (fun x : NNReal ↦ (x : ℝ≥0∞)) (by simp))
      have hraw :
          ∫ ω, PoissonPointProcess.expNeg (∫⁻ x, scaledId n x ∂ X ω) ∂(P : Measure Ω) =
            PoissonPointProcess.expNeg (scaledExponent n) := by
        simpa [scaledExponent] using
          PoissonPointProcess.linearLaplaceFunctional_nnreal
            P ν X hPPP (PoissonPointProcess.invSuccScale n) (hs_nonneg n)
      have hleftRewrite :
          (fun ω ↦ PoissonPointProcess.expNeg (∫⁻ x, scaledId n x ∂ X ω)) =
            (fun ω ↦ PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y ω)) := by
        funext ω
        simpa using congrArg PoissonPointProcess.expNeg (congrArg (fun f ↦ f ω) hlintegral)
      simpa [hleftRewrite] using hraw
    have hLeftOne :
        Filter.Tendsto
          (fun n : ℕ ↦ ∫ ω, PoissonPointProcess.expNeg (ENNReal.ofReal (PoissonPointProcess.invSuccScale n) * Y ω) ∂
            (P : Measure Ω))
          Filter.atTop (nhds 1) := by
      simpa [hLaplaceScaled] using hRight
    have hToRealOne : ((P : Measure Ω) A).toReal = 1 :=
      tendsto_nhds_unique hLeft hLeftOne
    exact (ENNReal.toReal_eq_one_iff ((P : Measure Ω) A)).mp hToRealOne
  tfae_finish

/-- Once the one-dimensional Poisson integral is almost surely finite,
its real-valued Laplace transform has the standard exponential form. -/
theorem PoissonPointProcess.pointIntegral_laplaceFormula
    {P : ProbabilityMeasure Ω} {ν : Measure NNReal} {X : Ω → Measure NNReal}
    (hX : IsPoissonPointProcess ν P X)
    (hfinite : (P : Measure Ω) {ω | PoissonPointProcess.pointIntegral X ω < ∞} = 1) :
    ∀ t : NNReal,
      ∫ ω,
          Real.exp (-((t : ℝ) * (PoissonPointProcess.pointIntegral X ω).toReal))
        ∂(P : Measure Ω) =
        Real.exp (∫ x : NNReal, (Real.exp (-((t : ℝ) * (x : ℝ))) - 1) ∂ν) :=
by
  intro t
  let Y : Ω → ℝ≥0∞ := PoissonPointProcess.pointIntegral X
  let scaledId : NonnegativeMeasurableFunction NNReal :=
    ⟨fun x ↦ ENNReal.ofReal (t : ℝ) * x,
      measurable_const.mul measurable_coe_nnreal_ennreal⟩
  let scaledExponent : ℝ≥0∞ := ∫⁻ x,
    (1 : ℝ≥0∞) - ENNReal.ofReal (PoissonPointProcess.expNeg (scaledId x)) ∂ν
  have hPPP : ProbabilityTheory.IsPoissonPointProcess ν P X := by
    simpa [IsPoissonPointProcess] using hX
  have hInt :
      Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) ν :=
    ((PoissonPointProcess.pointIntegral_finite_tfae hX).out 2 3).mp hfinite
  have hY_meas : Measurable Y := PoissonPointProcess.measurable_pointIntegral hX
  have hA_meas : MeasurableSet {ω | Y ω < ∞} := measurableSet_lt hY_meas measurable_const
  have hAeFinite : ∀ᵐ ω ∂(P : Measure Ω), Y ω < ∞ :=
    (mem_ae_iff_prob_eq_one hA_meas).2 hfinite
  have hs_nonneg : 0 ≤ (t : ℝ) := t.2
  have hkernel_meas :
      AEStronglyMeasurable (fun x : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ν := by
    have hmeas : Measurable (fun x : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (x : ℝ)))) := by
      fun_prop
    exact hmeas.aestronglyMeasurable
  have hkernel_nonneg :
      0 ≤ᵐ[ν] fun x : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (x : ℝ))) := by
    filter_upwards with x
    have hle : Real.exp (-((t : ℝ) * (x : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      nlinarith [t.2, x.2]
    exact sub_nonneg.mpr hle
  have hkernel_int :
      Integrable (fun x : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ν := by
    have hdom :
        Integrable (fun x : NNReal ↦ max 1 (t : ℝ) * min (1 : ℝ) (x : ℝ)) ν :=
      hInt.const_mul (max 1 (t : ℝ))
    refine Integrable.mono' hdom hkernel_meas ?_
    filter_upwards with x
    have hnonneg : 0 ≤ 1 - Real.exp (-((t : ℝ) * (x : ℝ))) := by
      have hle : Real.exp (-((t : ℝ) * (x : ℝ))) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        nlinarith [t.2, x.2]
      exact sub_nonneg.mpr hle
    have hle :
        1 - Real.exp (-((t : ℝ) * (x : ℝ))) ≤
          max 1 (t : ℝ) * min (1 : ℝ) (x : ℝ) :=
      PoissonPointProcess.one_sub_exp_neg_mul_le_max_mul_min (t : ℝ) hs_nonneg x
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have hscaledExponent_eq :
      scaledExponent =
        ENNReal.ofReal (∫ x : NNReal, (1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ∂ν) := by
    calc
      scaledExponent
          = ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ∂ν := by
              refine lintegral_congr_ae ?_
              filter_upwards with x
              simpa [scaledExponent, scaledId, ENNReal.ofReal_mul, hs_nonneg] using
                PoissonPointProcess.laplaceKernel_scale_eq_ofReal (t : ℝ) hs_nonneg x
      _ = ENNReal.ofReal (∫ x : NNReal, (1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ∂ν) := by
            symm
            exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hkernel_int hkernel_nonneg
  have hraw :
      ∫ ω, PoissonPointProcess.expNeg (∫⁻ x, scaledId x ∂ X ω) ∂(P : Measure Ω) =
        PoissonPointProcess.expNeg scaledExponent := by
    -- this is the linear-kernel specialization of the executable Laplace bridge.
    simpa [scaledExponent, scaledId] using
      PoissonPointProcess.linearLaplaceFunctional_nnreal P ν X hPPP (t : ℝ) t.2
  have hlintegral :
      (fun ω ↦ ∫⁻ x, scaledId x ∂ X ω) =
        fun ω ↦ ENNReal.ofReal (t : ℝ) * Y ω := by
    funext ω
    simpa [scaledId, Y, PoissonPointProcess.pointIntegral_def] using
      (lintegral_const_mul' (μ := X ω) (ENNReal.ofReal (t : ℝ))
        (fun x : NNReal ↦ (x : ℝ≥0∞)) (by simp))
  have hleft_ae :
      (fun ω ↦ PoissonPointProcess.expNeg (ENNReal.ofReal (t : ℝ) * Y ω)) =ᵐ[(P : Measure Ω)]
        (fun ω ↦ Real.exp (-((t : ℝ) * (Y ω).toReal))) := by
    filter_upwards [hAeFinite] with ω hω
    have hω_ne_top : Y ω ≠ ∞ := lt_top_iff_ne_top.mp hω
    have hmul_ne_top : ENNReal.ofReal (t : ℝ) * Y ω ≠ ∞ :=
      ENNReal.mul_ne_top (by simp [t.2]) hω_ne_top
    rw [PoissonPointProcess.expNeg, ite_eq_right hmul_ne_top, ENNReal.toReal_mul]
    simpa using
      congrArg (fun r : ℝ ↦ Real.exp (-(r * (Y ω).toReal))) (ENNReal.toReal_ofReal t.2)
  have hcentered :
      Integrable (fun x : NNReal ↦ Real.exp (-((t : ℝ) * (x : ℝ))) - 1) ν := by
    have hneg : Integrable (fun x : NNReal ↦ -(1 - Real.exp (-((t : ℝ) * (x : ℝ))))) ν :=
      hkernel_int.neg
    convert hneg using 1
    funext x
    ring
  calc
    ∫ ω, Real.exp (-((t : ℝ) * (PoissonPointProcess.pointIntegral X ω).toReal)) ∂(P : Measure Ω)
        = ∫ ω, PoissonPointProcess.expNeg (ENNReal.ofReal (t : ℝ) * Y ω) ∂(P : Measure Ω) := by
            symm
            exact integral_congr_ae hleft_ae
    _ = ∫ ω, PoissonPointProcess.expNeg (∫⁻ x, scaledId x ∂ X ω) ∂(P : Measure Ω) := by
          congr 1
          funext ω
          symm
          exact congrArg PoissonPointProcess.expNeg (congrArg (fun f ↦ f ω) hlintegral)
    _ = PoissonPointProcess.expNeg scaledExponent := hraw
    _ = Real.exp (∫ x : NNReal, (Real.exp (-((t : ℝ) * (x : ℝ))) - 1) ∂ν) := by
          rw [hscaledExponent_eq, PoissonPointProcess.expNeg]
          have hIntegral_nonneg :
              0 ≤ ∫ x : NNReal, (1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ∂ν :=
            integral_nonneg_of_ae hkernel_nonneg
          have hrewrite :
              -(∫ x : NNReal, (1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ∂ν) =
                ∫ x : NNReal, (Real.exp (-((t : ℝ) * (x : ℝ))) - 1) ∂ν := by
            calc
              -(∫ x : NNReal, (1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ∂ν)
                  = ∫ x : NNReal, -(1 - Real.exp (-((t : ℝ) * (x : ℝ)))) ∂ν := by
                      simpa using
                        (integral_neg
                          (f := fun x : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (x : ℝ)))) (μ := ν)).symm
              _ = ∫ x : NNReal, (Real.exp (-((t : ℝ) * (x : ℝ))) - 1) ∂ν := by
                    refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
                    ring
          rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hIntegral_nonneg, hrewrite]

namespace PoissonPointProcess

/-- For a Poisson point process with Lebesgue intensity on the nonnegative half-line,
the integral of a measurable nonnegative kernel is almost surely finite if the kernel
truncated at one is integrable with respect to the intensity. -/
theorem deterministicIntegral_ae_lt_top
    {Ω : Type u} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (X : Ω → Measure NNReal)
    (hX : ProbabilityTheory.IsPoissonPointProcess nnrealLebesgue P X)
    {g : NNReal → NNReal} (hg_meas : Measurable g)
    (hg_int : Integrable (fun y : NNReal ↦ min (1 : ℝ) (g y : ℝ)) nnrealLebesgue) :
    ∀ᵐ ω ∂(P : Measure Ω), (∫⁻ y, (g y : ENNReal) ∂ X ω) < ∞ := by
  let Y : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, (g y : ENNReal) ∂ X ω
  let A : Set Ω := {ω | Y ω < ∞}
  have hY_meas : Measurable Y := by
    -- Proof comment: the deterministic integral is measurable because the random measure map is.
    refine (Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hg_meas)).comp ?_
    exact hX.1.measurable
  have hA_meas : MeasurableSet A := measurableSet_lt hY_meas measurable_const
  have hs_nonneg : ∀ n, 0 ≤ invSuccScale n := by
    intro n
    have hn : 0 ≤ (n : ℝ) + 1 := by
      positivity
    simpa [invSuccScale] using one_div_nonneg.mpr hn
  let scale (n : ℕ) : NNReal := ⟨invSuccScale n, hs_nonneg n⟩
  let scaledG (n : ℕ) (y : NNReal) : NNReal := scale n * g y
  have hscaledG_meas (n : ℕ) : Measurable (scaledG n) :=
    measurable_const.mul hg_meas
  have hscaledG_coe (n : ℕ) (y : NNReal) :
      (scaledG n y : ℝ≥0∞) = ENNReal.ofReal (invSuccScale n) * (g y : ℝ≥0∞) := by
    change ((scale n * g y : NNReal) : ℝ≥0∞) = _
    rw [ENNReal.coe_mul, ENNReal.coe_nnreal_eq (scale n)]
    rfl
  let scaledExponent : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ y, (1 : ℝ≥0∞) - ENNReal.ofReal (expNeg (scaledG n y : ℝ≥0∞)) ∂nnrealLebesgue
  have hs_le_one : ∀ n, invSuccScale n ≤ 1 := by
    intro n
    have hn : (0 : ℝ) ≤ n := by
      exact_mod_cast Nat.zero_le n
    have hn' : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      linarith
    simpa [invSuccScale] using inv_le_one_of_one_le₀ hn'
  have hkernel_meas :
      ∀ n, AEStronglyMeasurable
        (fun y : NNReal ↦ 1 - Real.exp (-(invSuccScale n * (g y : ℝ)))) nnrealLebesgue := by
    intro n
    have h : Measurable (fun y : NNReal ↦ 1 - Real.exp (-(invSuccScale n * (g y : ℝ)))) := by
      fun_prop
    exact h.aestronglyMeasurable
  have hkernel_nonneg :
      ∀ n,
        0 ≤ᵐ[nnrealLebesgue] fun y : NNReal ↦ 1 - Real.exp (-(invSuccScale n * (g y : ℝ))) := by
    intro n
    filter_upwards with y
    have harg_nonneg : 0 ≤ invSuccScale n * (g y : ℝ) := by
      nlinarith [hs_nonneg n, (g y).2]
    have hle : Real.exp (-(invSuccScale n * (g y : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      linarith
    exact sub_nonneg.mpr hle
  have hkernel_int :
      ∀ n,
        Integrable (fun y : NNReal ↦ 1 - Real.exp (-(invSuccScale n * (g y : ℝ))))
          nnrealLebesgue := by
    intro n
    -- Proof comment: each scaled kernel is dominated by the truncated first-moment integrand.
    refine Integrable.mono' hg_int (hkernel_meas n) ?_
    filter_upwards with y
    have hnonneg : 0 ≤ 1 - Real.exp (-(invSuccScale n * (g y : ℝ))) := by
      have harg_nonneg : 0 ≤ invSuccScale n * (g y : ℝ) := by
        nlinarith [hs_nonneg n, (g y).2]
      have hle : Real.exp (-(invSuccScale n * (g y : ℝ))) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        linarith
      exact sub_nonneg.mpr hle
    have hle :
        1 - Real.exp (-(invSuccScale n * (g y : ℝ))) ≤ min (1 : ℝ) (g y : ℝ) :=
      one_sub_exp_neg_mul_le_min (invSuccScale n) (hs_le_one n) (g y)
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have hscaledExponent_eq :
      ∀ n,
        scaledExponent n =
          ENNReal.ofReal
            (∫ y : NNReal, (1 - Real.exp (-(invSuccScale n * (g y : ℝ)))) ∂nnrealLebesgue) := by
    intro n
    calc
      scaledExponent n
          =
        ∫⁻ y, ENNReal.ofReal (1 - Real.exp (-(invSuccScale n * (g y : ℝ)))) ∂nnrealLebesgue := by
              refine lintegral_congr_ae ?_
              filter_upwards with y
              simpa [scaledExponent, hscaledG_coe, ENNReal.ofReal_mul, hs_nonneg n] using
                laplaceKernel_scale_eq_ofReal (invSuccScale n) (hs_nonneg n) (g y)
      _ =
        ENNReal.ofReal
          (∫ y : NNReal, (1 - Real.exp (-(invSuccScale n * (g y : ℝ)))) ∂nnrealLebesgue) := by
            symm
            exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hkernel_int n)
              (hkernel_nonneg n)
  have hLeft :
      Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω, expNeg (ENNReal.ofReal (invSuccScale n) * Y ω) ∂
          (P : Measure Ω))
        Filter.atTop (nhds ((P : Measure Ω) A).toReal) :=
    tendsto_integral_expNeg_invSucc (μ := (P : Measure Ω)) hY_meas
  have hRight :
      Filter.Tendsto (fun n : ℕ ↦ expNeg (scaledExponent n)) Filter.atTop (nhds 1) := by
    have hrewrite :
        (fun n : ℕ ↦ expNeg (scaledExponent n)) =
          (fun n : ℕ ↦
            Real.exp
              (-(∫ y : NNReal, (1 - Real.exp (-(invSuccScale n * (g y : ℝ))))
                  ∂nnrealLebesgue))) := by
      funext n
      have hIntegral_nonneg :
          0 ≤
            ∫ y : NNReal, (1 - Real.exp (-(invSuccScale n * (g y : ℝ)))) ∂nnrealLebesgue :=
        integral_nonneg_of_ae (hkernel_nonneg n)
      have hscaled_ne_top : scaledExponent n ≠ ∞ := by
        rw [hscaledExponent_eq n]
        exact ENNReal.ofReal_ne_top
      rw [expNeg, ite_eq_right hscaled_ne_top, hscaledExponent_eq n, ENNReal.toReal_ofReal
        hIntegral_nonneg]
    rw [hrewrite]
    have hcont : Continuous (fun r : ℝ ↦ Real.exp (-r)) :=
      Real.continuous_exp.comp continuous_neg
    -- Proof comment: dominated convergence makes the deterministic exponent vanish.
    have htrunc_meas : Measurable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) := by
      fun_prop
    have htrunc_map :
        Integrable (fun x : NNReal ↦ min (1 : ℝ) (x : ℝ)) (Measure.map g nnrealLebesgue) :=
      (integrable_map_measure htrunc_meas.aestronglyMeasurable hg_meas.aemeasurable).2 hg_int
    have hkernel_map (n : ℕ) :
        (∫ x : NNReal, (1 - Real.exp (-(invSuccScale n * (x : ℝ))))
          ∂(Measure.map g nnrealLebesgue)) =
        ∫ y : NNReal, (1 - Real.exp (-(invSuccScale n * (g y : ℝ)))) ∂nnrealLebesgue := by
      have hmeas : Measurable (fun x : NNReal ↦ 1 - Real.exp (-(invSuccScale n * (x : ℝ)))) := by
        fun_prop
      exact integral_map hg_meas.aemeasurable hmeas.aestronglyMeasurable
    simpa [Function.comp_def, hkernel_map] using hcont.continuousAt.tendsto.comp
      (tendsto_integral_one_sub_exp_neg_invSucc (Measure.map g nnrealLebesgue) htrunc_map)
  have hLaplaceScaled :
      ∀ n,
        ∫ ω, expNeg (ENNReal.ofReal (invSuccScale n) * Y ω) ∂(P : Measure Ω) =
          expNeg (scaledExponent n) := by
    intro n
    -- Proof comment: specialize the PPP Laplace transform to the scaled deterministic integrand.
    have hlintegral :
        (fun ω ↦ ∫⁻ y, (scaledG n y : ℝ≥0∞) ∂ X ω) =
          (fun ω ↦ ENNReal.ofReal (invSuccScale n) * Y ω) := by
      funext ω
      simpa only [hscaledG_coe, Y] using
        (lintegral_const_mul' (μ := X ω) (ENNReal.ofReal (invSuccScale n))
          (fun y : NNReal ↦ (g y : ℝ≥0∞)) ENNReal.ofReal_ne_top)
    have hraw :
        ∫ ω, expNeg (∫⁻ y, (scaledG n y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω) =
          expNeg (scaledExponent n) := by
      simpa [scaledExponent] using
        laplaceFunctional_nnreal P nnrealLebesgue X hX (hscaledG_meas n)
    have hleftRewrite :
        (fun ω ↦ expNeg (∫⁻ y, (scaledG n y : ℝ≥0∞) ∂ X ω)) =
          (fun ω ↦ expNeg (ENNReal.ofReal (invSuccScale n) * Y ω)) := by
      funext ω
      simpa using congrArg expNeg (congrArg (fun f ↦ f ω) hlintegral)
    simpa [hleftRewrite] using hraw
  have hLeftOne :
      Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω, expNeg (ENNReal.ofReal (invSuccScale n) * Y ω) ∂
          (P : Measure Ω))
        Filter.atTop (nhds 1) := by
    simpa [hLaplaceScaled] using hRight
  have hToRealOne : ((P : Measure Ω) A).toReal = 1 :=
    tendsto_nhds_unique hLeft hLeftOne
  have hPA : (P : Measure Ω) A = 1 :=
    (ENNReal.toReal_eq_one_iff ((P : Measure Ω) A)).mp hToRealOne
  exact (mem_ae_iff_prob_eq_one hA_meas).2 hPA

/-- For a Poisson point process with Lebesgue intensity on the nonnegative half-line,
the real-valued integral of a measurable nonnegative kernel has the Poisson Laplace
transform at every nonnegative scale if the kernel truncated at one is integrable
with respect to the intensity. -/
theorem deterministicIntegral_laplaceFormula
    {Ω : Type u} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (X : Ω → Measure NNReal)
    (hX : ProbabilityTheory.IsPoissonPointProcess nnrealLebesgue P X)
    {g : NNReal → NNReal} (hg_meas : Measurable g)
    (hg_int : Integrable (fun y : NNReal ↦ min (1 : ℝ) (g y : ℝ)) nnrealLebesgue) :
    ∀ t : NNReal,
      ∫ ω, Real.exp (-((t : ℝ) * (∫⁻ y, (g y : ENNReal) ∂ X ω).toReal)) ∂(P : Measure Ω) =
        Real.exp (∫ y : NNReal, (Real.exp (-((t : ℝ) * (g y : ℝ))) - 1) ∂nnrealLebesgue) := by
  intro t
  let Y : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, (g y : ENNReal) ∂ X ω
  let scaledG (y : NNReal) : NNReal := t * g y
  have hscaledG_meas : Measurable scaledG :=
    measurable_const.mul hg_meas
  have hscaledG_coe (y : NNReal) :
      (scaledG y : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) * (g y : ℝ≥0∞) := by
    change ((t * g y : NNReal) : ℝ≥0∞) = _
    rw [ENNReal.coe_mul, ENNReal.coe_nnreal_eq t]
  let scaledExponent : ℝ≥0∞ := ∫⁻ y,
    (1 : ℝ≥0∞) - ENNReal.ofReal (expNeg (scaledG y : ℝ≥0∞)) ∂nnrealLebesgue
  have hY_meas : Measurable Y := by
    -- Proof comment: measurability is inherited from the random-measure map.
    refine (Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hg_meas)).comp ?_
    exact hX.1.measurable
  have hAeFinite :
      ∀ᵐ ω ∂(P : Measure Ω), Y ω < ∞ :=
    deterministicIntegral_ae_lt_top P X hX hg_meas hg_int
  have hs_nonneg : 0 ≤ (t : ℝ) := t.2
  have hkernel_meas :
      AEStronglyMeasurable
        (fun y : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (g y : ℝ)))) nnrealLebesgue := by
    have hmeas : Measurable (fun y : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (g y : ℝ)))) := by
      fun_prop
    exact hmeas.aestronglyMeasurable
  have hkernel_nonneg :
      0 ≤ᵐ[nnrealLebesgue] fun y : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (g y : ℝ))) := by
    filter_upwards with y
    have hle : Real.exp (-((t : ℝ) * (g y : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      nlinarith [t.2, (g y).2]
    exact sub_nonneg.mpr hle
  have hkernel_int :
      Integrable (fun y : NNReal ↦ 1 - Real.exp (-((t : ℝ) * (g y : ℝ)))) nnrealLebesgue := by
    have hdom :
        Integrable (fun y : NNReal ↦ max 1 (t : ℝ) * min (1 : ℝ) (g y : ℝ)) nnrealLebesgue := by
      simpa only [mul_comm] using hg_int.const_mul (max 1 (t : ℝ))
    refine Integrable.mono' hdom hkernel_meas ?_
    filter_upwards with y
    have hnonneg : 0 ≤ 1 - Real.exp (-((t : ℝ) * (g y : ℝ))) := by
      have hle : Real.exp (-((t : ℝ) * (g y : ℝ))) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        nlinarith [t.2, (g y).2]
      exact sub_nonneg.mpr hle
    have hle :
        1 - Real.exp (-((t : ℝ) * (g y : ℝ))) ≤
          max 1 (t : ℝ) * min (1 : ℝ) (g y : ℝ) :=
      one_sub_exp_neg_mul_le_max_mul_min (t : ℝ) hs_nonneg (g y)
    simpa [Real.norm_of_nonneg hnonneg] using hle
  have hscaledExponent_eq :
      scaledExponent =
        ENNReal.ofReal
          (∫ y : NNReal, (1 - Real.exp (-((t : ℝ) * (g y : ℝ)))) ∂nnrealLebesgue) := by
    calc
      scaledExponent
          =
        ∫⁻ y, ENNReal.ofReal (1 - Real.exp (-((t : ℝ) * (g y : ℝ)))) ∂nnrealLebesgue := by
              refine lintegral_congr_ae ?_
              filter_upwards with y
              simpa [scaledExponent, hscaledG_coe, ENNReal.ofReal_mul, hs_nonneg] using
                laplaceKernel_scale_eq_ofReal (t : ℝ) hs_nonneg (g y)
      _ =
        ENNReal.ofReal
          (∫ y : NNReal, (1 - Real.exp (-((t : ℝ) * (g y : ℝ)))) ∂nnrealLebesgue) := by
            symm
            exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hkernel_int hkernel_nonneg
  have hraw :
      ∫ ω, expNeg (∫⁻ y, (scaledG y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω) =
        expNeg scaledExponent := by
    simpa [scaledExponent] using
      laplaceFunctional_nnreal P nnrealLebesgue X hX hscaledG_meas
  have hlintegral :
      (fun ω ↦ ∫⁻ y, (scaledG y : ℝ≥0∞) ∂ X ω) =
        fun ω ↦ ENNReal.ofReal (t : ℝ) * Y ω := by
    funext ω
    simpa only [hscaledG_coe, Y] using
      (lintegral_const_mul' (μ := X ω) (ENNReal.ofReal (t : ℝ))
        (fun y : NNReal ↦ (g y : ℝ≥0∞)) ENNReal.ofReal_ne_top)
  have hleft_ae :
      (fun ω ↦ expNeg (ENNReal.ofReal (t : ℝ) * Y ω)) =ᵐ[(P : Measure Ω)]
        (fun ω ↦ Real.exp (-((t : ℝ) * (Y ω).toReal))) := by
    filter_upwards [hAeFinite] with ω hω
    have hω_ne_top : Y ω ≠ ∞ := lt_top_iff_ne_top.mp hω
    have hmul_ne_top : ENNReal.ofReal (t : ℝ) * Y ω ≠ ∞ :=
      ENNReal.mul_ne_top (by simp [t.2]) hω_ne_top
    rw [expNeg, ite_eq_right hmul_ne_top, ENNReal.toReal_mul]
    simpa using congrArg (fun r : ℝ ↦ Real.exp (-(r * (Y ω).toReal)))
      (ENNReal.toReal_ofReal t.2)
  calc
    ∫ ω, Real.exp (-((t : ℝ) * (∫⁻ y, (g y : ENNReal) ∂ X ω).toReal)) ∂(P : Measure Ω)
        = ∫ ω, expNeg (ENNReal.ofReal (t : ℝ) * Y ω) ∂(P : Measure Ω) := by
            -- Proof comment: on the almost-sure finite event, `expNeg` becomes the
            -- ordinary exponential.
            symm
            exact integral_congr_ae hleft_ae
    _ = ∫ ω, expNeg (∫⁻ y, (scaledG y : ℝ≥0∞) ∂ X ω) ∂(P : Measure Ω) := by
          congr 1
          funext ω
          symm
          exact congrArg expNeg (congrArg (fun f ↦ f ω) hlintegral)
    _ = expNeg scaledExponent := hraw
    _ = Real.exp (∫ y : NNReal, (Real.exp (-((t : ℝ) * (g y : ℝ))) - 1) ∂nnrealLebesgue) := by
          rw [hscaledExponent_eq, expNeg]
          have hIntegral_nonneg :
              0 ≤ ∫ y : NNReal, (1 - Real.exp (-((t : ℝ) * (g y : ℝ)))) ∂nnrealLebesgue :=
            integral_nonneg_of_ae hkernel_nonneg
          rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hIntegral_nonneg]
          congr 1
          rw [← integral_neg]
          refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
          ring

end PoissonPointProcess

end ProbabilityTheory
