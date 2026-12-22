/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Product mollifiers on Euclidean space

The normalized exponential mollifier on the real line gives unit-mass coordinate product
kernels at every positive scale. The product kernels act on functions by convolution.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Convolution ENNReal Pointwise Topology

namespace GaussianSobolev

variable {n : ℕ}

/-- The unnormalized mollifier kernel on ℝ equals `exp(-1/(1-x²))` for `|x| < 1`
and vanishes elsewhere. -/
noncomputable def stdMollifierKernel (x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (-1 / (1 - x^2)) else 0

/-- Normalization constant for the mollifier so that ∫ ρ = 1 -/
noncomputable def stdMollifierConst : ℝ :=
  (∫ x in Set.Ioo (-1 : ℝ) 1, stdMollifierKernel x)⁻¹

/-- The normalized smooth mollifier has function support in `(-1, 1)` and integral one. -/
noncomputable def stdMollifier (x : ℝ) : ℝ :=
  stdMollifierConst * stdMollifierKernel x

/-- The unnormalized kernel is everywhere nonnegative. -/
lemma stdMollifierKernel_nonneg (x : ℝ) : 0 ≤ stdMollifierKernel x := by
  unfold stdMollifierKernel
  split_ifs with h
  · exact Real.exp_nonneg _
  · rfl

/-- The unnormalized kernel is strictly positive in the open unit interval `(-1, 1)`. -/
lemma stdMollifierKernel_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 0 < stdMollifierKernel x := by
  unfold stdMollifierKernel
  simp only [hx, ↓reduceIte]
  exact Real.exp_pos _

/-- {x | |x| < 1} equals Metric.ball 0 1 in ℝ -/
private lemma abs_lt_one_eq_ball : {x : ℝ | |x| < 1} = Metric.ball 0 1 := by
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]

/-- The mollifier kernel is measurable -/
lemma stdMollifierKernel_measurable : Measurable stdMollifierKernel := by
  unfold stdMollifierKernel
  have h_meas_set : MeasurableSet {x : ℝ | |x| < 1} := by
    rw [abs_lt_one_eq_ball]; exact measurableSet_ball
  refine Measurable.ite h_meas_set ?_ ?_
  · apply Measurable.exp
    apply Measurable.div measurable_const
    exact measurable_const.sub (measurable_id.pow_const 2)
  · exact measurable_const

/-- On (-1, 1), stdMollifierKernel equals exp(-1/(1-x²)) -/
lemma stdMollifierKernel_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    stdMollifierKernel x = Real.exp (-1 / (1 - x^2)) := by
  unfold stdMollifierKernel
  simp only [Set.mem_Ioo] at hx
  have h : |x| < 1 := abs_lt.mpr hx
  simp only [h, ↓reduceIte]

/-- The mollifier kernel is bounded by 1 -/
lemma stdMollifierKernel_le_one (x : ℝ) : stdMollifierKernel x ≤ 1 := by
  unfold stdMollifierKernel
  split_ifs with h
  · rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0)
    have hx2 : x^2 < 1 := by
      have h1 : |x|^2 = x^2 := sq_abs x
      have h2 : |x|^2 < 1 := by
        have habs_nn : 0 ≤ |x| := abs_nonneg x
        calc |x|^2 = |x| * |x| := sq |x|
          _ < 1 * 1 := by nlinarith
          _ = 1 := one_mul 1
      linarith [h1, h2]
    linarith
  · exact zero_le_one

/-- The mollifier kernel is integrable on (-1,1) -/
lemma stdMollifierKernel_integrableOn_Ioo : IntegrableOn stdMollifierKernel (Set.Ioo (-1) 1) := by
  refine IntegrableOn.of_bound ?_ stdMollifierKernel_measurable.aestronglyMeasurable.restrict 1 ?_
  · rw [Real.volume_Ioo]
    simp only [sub_neg_eq_add, one_add_one_eq_two]
    exact ENNReal.ofReal_lt_top
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (stdMollifierKernel_nonneg x)]
    exact stdMollifierKernel_le_one x

/-- The integral of the mollifier kernel over (-1,1) is positive -/
lemma stdMollifierKernel_integral_pos :
    0 < ∫ x in Set.Ioo (-1 : ℝ) 1, stdMollifierKernel x := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · -- The support intersects Ioo (-1) 1 with positive measure
    have h_supp : Set.Ioo (-1 : ℝ) 1 ⊆ Function.support stdMollifierKernel := by
      intro x hx
      simp only [Function.mem_support, ne_eq]
      have : 0 < stdMollifierKernel x := by
        simp only [Set.mem_Ioo] at hx
        exact stdMollifierKernel_pos_of_abs_lt_one (abs_lt.mpr hx)
      linarith
    calc volume (Function.support stdMollifierKernel ∩ Set.Ioo (-1) 1)
        = volume (Set.Ioo (-1 : ℝ) 1) := by
          congr 1
          ext x
          constructor
          · exact fun ⟨_, h2⟩ => h2
          · exact fun h => ⟨h_supp h, h⟩
      _ > 0 := by
          rw [Real.volume_Ioo]
          simp only [sub_neg_eq_add, one_add_one_eq_two, ENNReal.ofReal_pos]
          norm_num
  · -- Nonneg a.e.
    filter_upwards with x
    exact stdMollifierKernel_nonneg x
  · -- Integrable
    exact stdMollifierKernel_integrableOn_Ioo

/-- The reciprocal of the unnormalized kernel’s mass is strictly positive. -/
lemma stdMollifierConst_pos : 0 < stdMollifierConst := by
  unfold stdMollifierConst
  exact inv_pos.mpr stdMollifierKernel_integral_pos

/-- The normalization constant is nonnegative. -/
lemma stdMollifierConst_nonneg : 0 ≤ stdMollifierConst :=
  le_of_lt stdMollifierConst_pos

/-- The normalized mollifier is everywhere nonnegative. -/
lemma stdMollifier_nonneg (x : ℝ) : 0 ≤ stdMollifier x := by
  unfold stdMollifier
  exact mul_nonneg stdMollifierConst_nonneg (stdMollifierKernel_nonneg x)

/-- The function support of the normalized mollifier lies in the open interval `(-1, 1)`. -/
lemma stdMollifier_support : Function.support stdMollifier ⊆ Set.Ioo (-1) 1 := by
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  unfold stdMollifier stdMollifierKernel at hx
  split_ifs at hx with h
  · simp only [Set.mem_Ioo, abs_lt] at h ⊢
    exact h
  · simp at hx

/-- The normalized mollifier has compact topological support contained in `[-1, 1]`. -/
lemma stdMollifier_hasCompactSupport : HasCompactSupport stdMollifier := by
  rw [hasCompactSupport_def]
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -1) (b := 1)) isClosed_closure
  calc closure (Function.support stdMollifier)
      ⊆ closure (Set.Ioo (-1) 1) := closure_mono stdMollifier_support
    _ = Set.Icc (-1) 1 := closure_Ioo (ne_of_lt (neg_lt_self one_pos))

/-! ### Smoothness of the Standard Mollifier

The key insight is that stdMollifierKernel x = expNegInvGlue (1 - x²).
Since expNegInvGlue is smooth (from Mathlib) and x ↦ 1 - x² is smooth (polynomial),
their composition is smooth.
-/

/-- stdMollifierKernel equals expNegInvGlue composed with 1 - x² -/
lemma stdMollifierKernel_eq_expNegInvGlue (x : ℝ) :
    stdMollifierKernel x = expNegInvGlue (1 - x^2) := by
  unfold stdMollifierKernel
  by_cases h : |x| < 1
  · -- When |x| < 1, we have 1 - x² > 0, so expNegInvGlue gives exp(...)
    simp only [h, ↓reduceIte]
    have habs_sq : |x|^2 < 1 := by nlinarith [h, abs_nonneg x]
    have hx2 : x^2 < 1 := by rwa [sq_abs] at habs_sq
    have hpos : 0 < 1 - x^2 := by linarith
    -- expNegInvGlue y = if y ≤ 0 then 0 else exp(-y⁻¹)
    simp only [expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
    congr 1
    field_simp
  · -- When |x| ≥ 1, we have 1 - x² ≤ 0, so expNegInvGlue gives 0
    simp only [h, ↓reduceIte]
    have habs_sq : 1 ≤ |x|^2 := by
      push Not at h
      nlinarith [h, abs_nonneg x]
    have hx2 : 1 ≤ x^2 := by rwa [sq_abs] at habs_sq
    have hnonpos : 1 - x^2 ≤ 0 := by linarith
    exact (expNegInvGlue.zero_of_nonpos hnonpos).symm

/-- The mollifier kernel is smooth (C^∞). -/
lemma stdMollifierKernel_contDiff : ContDiff ℝ (⊤ : ℕ∞) stdMollifierKernel := by
  have h : stdMollifierKernel = expNegInvGlue ∘ (fun x => 1 - x^2) := by
    ext x; exact stdMollifierKernel_eq_expNegInvGlue x
  rw [h]
  have h_all : ∀ n : ℕ, ContDiff ℝ n (expNegInvGlue ∘ (fun x => 1 - x^2)) := by
    intro n
    apply ContDiff.comp (expNegInvGlue.contDiff (n := n))
    exact contDiff_const.sub (contDiff_id.pow 2)
  exact contDiff_infty.2 h_all

/-- The standard mollifier is smooth (C^∞) -/
lemma stdMollifier_contDiff : ContDiff ℝ (⊤ : ℕ∞) stdMollifier := by
  unfold stdMollifier
  exact contDiff_const.mul stdMollifierKernel_contDiff

/-- The unnormalized kernel vanishes outside the open interval `(-1, 1)`. -/
lemma stdMollifierKernel_eq_zero_outside {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    stdMollifierKernel x = 0 := by
  unfold stdMollifierKernel
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  have habs : ¬ |x| < 1 := by
    simp only [abs_lt, not_and_or, not_lt]
    cases hx with
    | inl h => left; exact h
    | inr h => right; exact h
  simp only [habs, ↓reduceIte]

/-- The normalized mollifier vanishes outside the open interval `(-1, 1)`. -/
lemma stdMollifier_eq_zero_outside {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    stdMollifier x = 0 := by
  unfold stdMollifier
  simp only [stdMollifierKernel_eq_zero_outside hx, mul_zero]

/-- The normalized mollifier is measurable. -/
lemma stdMollifier_measurable : Measurable stdMollifier := by
  exact measurable_const.mul stdMollifierKernel_measurable

/-- The normalized mollifier is integrable with respect to Lebesgue measure on the real line. -/
lemma stdMollifier_integrable : Integrable stdMollifier := by
  have h : IntegrableOn stdMollifier (Set.Ioo (-1) 1) := by
    refine IntegrableOn.of_bound ?_ ?_ stdMollifierConst ?_
    · rw [Real.volume_Ioo]; simp
    · exact stdMollifier_measurable.aestronglyMeasurable.restrict
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (stdMollifier_nonneg x)]
      unfold stdMollifier
      calc stdMollifierConst * stdMollifierKernel x
          ≤ stdMollifierConst * 1 := by
            apply mul_le_mul_of_nonneg_left (stdMollifierKernel_le_one x) stdMollifierConst_nonneg
        _ = stdMollifierConst := mul_one _
  have h_eq : stdMollifier = Set.indicator (Set.Ioo (-1) 1) stdMollifier := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [Set.indicator_apply, hx, ↓reduceIte]
    · simp only [Set.indicator_apply, hx, ↓reduceIte, stdMollifier_eq_zero_outside hx]
  rw [h_eq]
  exact IntegrableOn.integrable_indicator h measurableSet_Ioo

/-- The normalized mollifier has Lebesgue integral one. -/
lemma stdMollifier_integral_eq_one : ∫ x, stdMollifier x = 1 := by
  -- The integral is just over the support Ioo (-1) 1
  have h_eq : ∫ x, stdMollifier x = ∫ x in Set.Ioo (-1 : ℝ) 1, stdMollifier x := by
    symm
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [Set.indicator_apply, hx, ↓reduceIte]
    · simp only [Set.indicator_apply, hx, ↓reduceIte, stdMollifier_eq_zero_outside hx]
  rw [h_eq]
  -- Unfold and rewrite as constant times kernel
  simp only [stdMollifier]
  -- Pull the constant out of the set integral
  rw [MeasureTheory.integral_const_mul]
  -- Now show constant * kernel_integral = 1
  unfold stdMollifierConst
  rw [inv_mul_cancel₀]
  exact ne_of_gt stdMollifierKernel_integral_pos

/-- Scaled mollifier: ρ_ε(x) = ε^{-1} ρ(x/ε) -/
noncomputable def stdMollifierEps (ε : ℝ) (x : ℝ) : ℝ :=
  ε⁻¹ * stdMollifier (x / ε)

/-- At positive scale, the dilated mollifier is everywhere nonnegative. -/
lemma stdMollifierEps_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ stdMollifierEps ε x := by
  unfold stdMollifierEps
  apply mul_nonneg (inv_nonneg.mpr hε.le) (stdMollifier_nonneg _)

/-- At positive scale `ε`, the dilated mollifier vanishes where `ε ≤ |x|`. -/
lemma stdMollifierEps_eq_zero_of_abs_ge {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : ε ≤ |x|) :
    stdMollifierEps ε x = 0 := by
  unfold stdMollifierEps
  have h : x / ε ∉ Set.Ioo (-1 : ℝ) 1 := by
    simp only [Set.mem_Ioo, not_and, not_lt]
    intro hleft
    have hx_pos : x > -ε := by
      have h1 : (-1 : ℝ) * ε < x := by
        calc (-1 : ℝ) * ε = -ε := by ring
          _ = (-ε / ε) * ε := by rw [div_mul_cancel₀]; exact ne_of_gt hε
          _ < (x / ε) * ε := by apply mul_lt_mul_of_pos_right; rw [neg_div]; simp [ne_of_gt hε]; exact hleft; exact hε
          _ = x := by rw [div_mul_cancel₀]; exact ne_of_gt hε
      linarith
    have hx_ge : x ≥ ε := by
      rcases abs_cases x with ⟨habs, _⟩ | ⟨habs, hxneg⟩
      · rw [habs] at hx; exact hx
      · rw [habs] at hx; linarith
    have h3 : ε / ε ≤ x / ε := by
      apply div_le_div_of_nonneg_right hx_ge hε.le
    simp only [div_self (ne_of_gt hε)] at h3
    exact h3
  rw [stdMollifier_eq_zero_outside h, mul_zero]

/-- At positive scale `ε`, the dilated mollifier has function support in `(-ε, ε)`. -/
lemma stdMollifierEps_support {ε : ℝ} (hε : 0 < ε) :
    Function.support (stdMollifierEps ε) ⊆ Set.Ioo (-ε) ε := by
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra h
  simp only [Set.mem_Ioo, not_and, not_lt] at h
  -- h : -ε < x → ε ≤ x
  -- We need |x| ≥ ε
  have habs : ε ≤ |x| := by
    by_cases hxneg : x < 0
    · -- x < 0, so |x| = -x, and we need ε ≤ -x, i.e., x ≤ -ε
      rw [abs_of_neg hxneg]
      by_contra hc; push Not at hc
      -- hc : -x < ε, i.e., -ε < x
      have : ε ≤ x := h (by linarith)
      linarith
    · -- x ≥ 0, so |x| = x, and h gives ε ≤ x when -ε < x
      push Not at hxneg
      rw [abs_of_nonneg hxneg]
      exact h (by linarith)
  exact hx (stdMollifierEps_eq_zero_of_abs_ge hε habs)

/-- At positive scale, the dilated mollifier has Lebesgue integral one. -/
lemma stdMollifierEps_integral_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ x, stdMollifierEps ε x = 1 := by
  unfold stdMollifierEps
  rw [MeasureTheory.integral_const_mul]
  -- Change of variables: x/ε = ε⁻¹ • x
  have h_eq : (fun x => stdMollifier (x / ε)) = (fun x => stdMollifier (ε⁻¹ • x)) := by
    ext x; simp [div_eq_inv_mul, smul_eq_mul]
  rw [h_eq]
  -- Use integral_comp_smul: ∫ f(R • x) = |R^{-dim}| • ∫ f(x)
  -- For dim = 1: ∫ f(ε⁻¹ • x) = |ε| • ∫ f(x)
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg volume stdMollifier ε⁻¹ (hR := inv_nonneg.mpr hε.le)]
  have hdim : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  simp only [hdim, pow_one, inv_inv, smul_eq_mul, stdMollifier_integral_eq_one, mul_one]
  field_simp

/-- The scaled mollifier is smooth (C^∞) -/
lemma stdMollifierEps_contDiff {ε : ℝ} (_hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (stdMollifierEps ε) := by
  unfold stdMollifierEps
  apply ContDiff.mul contDiff_const
  exact stdMollifier_contDiff.comp (contDiff_id.div_const ε)

/-- n-dimensional mollifier: product of 1D mollifiers -/
noncomputable def stdMollifierPi (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, stdMollifierEps ε (x i)

/-- At positive scale, the coordinate product mollifier is everywhere nonnegative. -/
lemma stdMollifierPi_nonneg (ε : ℝ) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ stdMollifierPi n ε x := by
  unfold stdMollifierPi stdMollifierEps
  apply Finset.prod_nonneg
  intro i _
  apply mul_nonneg
  · exact inv_nonneg.mpr hε.le
  · exact stdMollifier_nonneg _

/-- At positive scale `ε`, the coordinate product mollifier has compact topological support
in the closed ball of radius `ε * Real.sqrt n`. -/
lemma stdMollifierPi_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (stdMollifierPi n ε) := by
  -- The support is contained in the cube {x : ∀ i, |x i| < ε}
  -- which is contained in closedBall 0 (ε * √n)
  apply HasCompactSupport.intro' (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ε * Real.sqrt n))
  · exact isCompact_closedBall 0 _
  · exact Metric.isClosed_closedBall
  · intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hx
    push Not at hx
    unfold stdMollifierPi
    -- If ‖x‖ > ε√n, by pigeonhole some |x i| ≥ ε
    -- Proof: if all |x i| < ε, then ‖x‖² = ∑ᵢ (x i)² < n * ε² = (ε√n)², contradiction
    by_cases hn : n = 0
    · -- For n = 0, the zero-dimensional Euclidean space is trivial and ‖x‖ = 0, contradicting hx : 0 < ‖x‖
      subst hn
      have hnorm_zero : ‖x‖ = 0 := by
        simp only [EuclideanSpace.norm_eq, Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, hnorm_zero] at hx
      exact absurd hx (lt_irrefl 0)
    · have hexists : ∃ i : Fin n, ε ≤ |x i| := by
        by_contra h
        push Not at h
        have hbound : ‖x‖^2 ≤ n * ε^2 := by
          have hnorm_sq : ‖x‖^2 = ∑ i : Fin n, ‖x i‖^2 := EuclideanSpace.norm_sq_eq x
          rw [hnorm_sq]
          calc ∑ i : Fin n, ‖x i‖^2
              ≤ ∑ i : Fin n, ε^2 := Finset.sum_le_sum (fun i _ => by
                  have hi := h i
                  simp only [Real.norm_eq_abs]
                  -- Since |x i| ≥ 0 and ε ≥ 0, use sq_le_sq₀
                  exact (sq_le_sq₀ (abs_nonneg _) hε.le).mpr (le_of_lt hi))
            _ = n * ε^2 := by simp [Finset.sum_const]
        have hsqrt : ‖x‖ ≤ ε * Real.sqrt n := by
          have h1 : ‖x‖^2 ≤ (ε * Real.sqrt n)^2 := by
            calc ‖x‖^2 ≤ n * ε^2 := hbound
              _ = ε^2 * n := by ring
              _ = (ε * Real.sqrt n)^2 := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          have heps_sqrt_nn : 0 ≤ ε * Real.sqrt n := by positivity
          have h2 := abs_le_of_sq_le_sq h1 heps_sqrt_nn
          rwa [abs_of_nonneg (norm_nonneg x)] at h2
        linarith
      obtain ⟨i, hi⟩ := hexists
      have hzero : stdMollifierEps ε (x i) = 0 := stdMollifierEps_eq_zero_of_abs_ge hε hi
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero

/-- At positive scale `ε`, the topological support of the product mollifier is contained
in the closed ball of radius `ε * Real.sqrt n`. -/
lemma stdMollifierPi_tsupport_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (stdMollifierPi n ε) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ε * Real.sqrt n) := by
  -- The tsupport ⊆ closure K where K = closedBall 0 (ε * √n) was used in HasCompactSupport.intro'
  -- Since closedBall is closed, its closure is itself
  intro x hx
  by_contra hx_not_in
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not_in
  -- For x with ‖x‖ > ε√n, we show stdMollifierPi n ε = 0 in a neighborhood of x
  -- Hence x ∉ closure(support), i.e., x ∉ tsupport
  have h_zero_nhd : ∀ᶠ y in 𝓝 x, stdMollifierPi n ε y = 0 := by
    -- The set {y | ‖y‖ > ε * √n} is open and contains x
    have h_open : IsOpen {y : EuclideanSpace ℝ (Fin n) | ε * Real.sqrt n < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [h_open.mem_nhds hx_not_in] with y hy
    -- For y with ‖y‖ > ε * √n, use the same pigeonhole argument
    by_cases hn : n = 0
    · subst hn
      simp only [EuclideanSpace.norm_eq, Finset.univ_eq_empty, Finset.sum_empty,
        Real.sqrt_zero, Nat.cast_zero, mul_zero] at hy
      exact absurd hy (lt_irrefl _)
    · have hexists : ∃ i : Fin n, ε ≤ |y i| := by
        by_contra h
        push Not at h
        have hbound : ‖y‖^2 ≤ n * ε^2 := by
          have hnorm_sq : ‖y‖^2 = ∑ i : Fin n, ‖y i‖^2 := EuclideanSpace.norm_sq_eq y
          rw [hnorm_sq]
          calc ∑ i : Fin n, ‖y i‖^2
              ≤ ∑ i : Fin n, ε^2 := Finset.sum_le_sum (fun i _ => by
                  have hi := h i
                  simp only [Real.norm_eq_abs]
                  exact (sq_le_sq₀ (abs_nonneg _) hε.le).mpr (le_of_lt hi))
            _ = n * ε^2 := by simp [Finset.sum_const]
        have hsqrt : ‖y‖ ≤ ε * Real.sqrt n := by
          have h1 : ‖y‖^2 ≤ (ε * Real.sqrt n)^2 := by
            calc ‖y‖^2 ≤ n * ε^2 := hbound
              _ = ε^2 * n := by ring
              _ = (ε * Real.sqrt n)^2 := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          have heps_sqrt_nn : 0 ≤ ε * Real.sqrt n := by positivity
          have h2 := abs_le_of_sq_le_sq h1 heps_sqrt_nn
          rwa [abs_of_nonneg (norm_nonneg y)] at h2
        linarith
      obtain ⟨i, hi⟩ := hexists
      have hzero : stdMollifierEps ε (y i) = 0 := stdMollifierEps_eq_zero_of_abs_ge hε hi
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h_not_in_support : ∀ᶠ y in 𝓝 x, y ∉ Function.support (stdMollifierPi n ε) := by
    filter_upwards [h_zero_nhd] with y hy
    simp only [Function.mem_support, not_not, hy]
  rw [tsupport, mem_closure_iff_frequently] at hx
  exact hx.and_eventually h_not_in_support |>.exists.elim fun y hy =>
    hy.2 hy.1

/-- The n-dimensional mollifier is smooth (C^∞) -/
lemma stdMollifierPi_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (stdMollifierPi n ε) := by
  unfold stdMollifierPi
  -- The function can be written as f x = ∏ i, (g i) x where g i = stdMollifierEps ε ∘ coord i
  have h_eq : (fun x : EuclideanSpace ℝ (Fin n) => ∏ i, stdMollifierEps ε (x i)) =
      ∏ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) => stdMollifierEps ε (x i)) := by
    ext x
    simp only [Finset.prod_apply]
  rw [h_eq]
  apply contDiff_infty.2
  intro m
  apply contDiff_prod' (t := Finset.univ)
  intro i _
  -- Each factor is stdMollifierEps ε ∘ (fun x => x i), composition of smooth functions
  exact ((contDiff_infty.1 (stdMollifierEps_contDiff hε) m)).comp
    ((contDiff_piLp_apply (n := ⊤) 2 (i := i)).of_le le_top)

/-- At positive scale, the coordinate product mollifier has Euclidean volume integral one. -/
lemma stdMollifierPi_integral_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ x, stdMollifierPi n ε x = 1 := by
  -- By Fubini, the integral of a product equals the product of integrals
  unfold stdMollifierPi
  -- Volume on EuclideanSpace ℝ (Fin n) = PiLp 2 (fun _ => ℝ) equals pushforward of volume on Fin n → ℝ via toLp
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) = Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq.symm
  rw [hvol]
  rw [integral_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ))]
  -- Now the integrand is ∏ i, stdMollifierEps ε (toLp 2 x i) = ∏ i, stdMollifierEps ε (x i)
  simp only [MeasurableEquiv.coe_toLp]
  -- Use Fubini (volume version): ∫ ∏ᵢ fᵢ(xᵢ) = (∫ fᵢ)^n
  rw [integral_fintype_prod_volume_eq_pow]
  -- Each 1D integral is 1
  simp only [stdMollifierEps_integral_eq_one hε, one_pow]

/-! ### First absolute moment of the product kernel -/

/-- First moment of the standard mollifier (finite constant depending on dimension).
This is ∫ ‖z‖ * ρ₁(z) dz where ρ₁ is the unit-scale mollifier. -/
noncomputable def mollifierFirstMoment (n : ℕ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ * stdMollifierPi n 1 z

/-- The first absolute moment of the unit-scale product mollifier is nonnegative. -/
lemma mollifierFirstMoment_nonneg : 0 ≤ mollifierFirstMoment n := by
  unfold mollifierFirstMoment
  apply integral_nonneg
  intro z
  exact mul_nonneg (norm_nonneg _) (stdMollifierPi_nonneg 1 one_pos z)

/-- At positive scale `ε`, the first absolute moment integrand `‖z‖ * ρ_ε(z)` is
volume-integrable because it is continuous with compact support. -/
lemma integrable_norm_mul_stdMollifierPi {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ * stdMollifierPi n ε z) volume := by
  -- ‖z‖ * ρ_ε(z) is continuous
  have h_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ * stdMollifierPi n ε z) :=
    continuous_norm.mul (stdMollifierPi_contDiff hε).continuous
  -- The support is contained in the support of ρ_ε which is compact
  have h_supp : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ * stdMollifierPi n ε z) :=
    (stdMollifierPi_hasCompactSupport hε).mul_left
  exact h_cont.integrable_of_hasCompactSupport h_supp

/-- The first moment integral ∫ ‖z‖ * ρ_ε(z) dz is bounded by ε * √n.

On the support of ρ_ε (contained in closedBall 0 (ε√n)), we have ‖z‖ ≤ ε√n.
Since ∫ ρ_ε = 1, we get ∫ ‖z‖ * ρ_ε ≤ ε√n. -/
lemma integral_norm_mul_stdMollifierPi_le {ε : ℝ} (hε : 0 < ε) :
    ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ * stdMollifierPi n ε z ≤ ε * Real.sqrt n := by
  calc ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ * stdMollifierPi n ε z
      ≤ ∫ z : EuclideanSpace ℝ (Fin n), (ε * Real.sqrt n) * stdMollifierPi n ε z := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun z => mul_nonneg (norm_nonneg _) (stdMollifierPi_nonneg ε hε z)
        · exact (integrable_of_integral_eq_one (stdMollifierPi_integral_eq_one hε)).const_mul
            (ε * Real.sqrt n)
        · apply ae_of_all _
          intro z
          by_cases hz : z ∈ tsupport (stdMollifierPi n ε)
          · -- On the support, ‖z‖ ≤ ε * √n
            have h_in_ball := stdMollifierPi_tsupport_subset hε hz
            rw [Metric.mem_closedBall, dist_zero_right] at h_in_ball
            exact mul_le_mul_of_nonneg_right h_in_ball (stdMollifierPi_nonneg ε hε z)
          · -- Outside the support, ρ_ε(z) = 0
            have hz_zero : stdMollifierPi n ε z = 0 := by
              by_contra h
              exact hz (subset_closure (Function.mem_support.mpr h))
            simp only [hz_zero, mul_zero, le_refl]
    _ = (ε * Real.sqrt n) * ∫ z : EuclideanSpace ℝ (Fin n), stdMollifierPi n ε z := by
        rw [MeasureTheory.integral_const_mul]
    _ = ε * Real.sqrt n := by
        rw [stdMollifierPi_integral_eq_one hε, mul_one]

/-- The first absolute moment of the product mollifier tends to zero as the scale
tends to zero from above. -/
lemma tendsto_integral_norm_mul_stdMollifierPi :
    Filter.Tendsto (fun ε => ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ * stdMollifierPi n ε z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  -- Choose ε₀ such that ε₀ * √n < δ
  use δ / (Real.sqrt n + 1)
  constructor
  · positivity
  · intro ε hε_mem hε_dist
    have hε_pos : 0 < ε := hε_mem
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun z =>
        mul_nonneg (norm_nonneg _) (stdMollifierPi_nonneg ε hε_pos z))]
    have hε_small : ε < δ / (Real.sqrt n + 1) := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos] at hε_dist
      exact hε_dist
    have h_sqrt_bound : Real.sqrt n ≤ Real.sqrt n + 1 := by linarith
    calc ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ * stdMollifierPi n ε z
        ≤ ε * Real.sqrt n := integral_norm_mul_stdMollifierPi_le hε_pos
      _ ≤ ε * (Real.sqrt n + 1) := by
          apply mul_le_mul_of_nonneg_left h_sqrt_bound (le_of_lt hε_pos)
      _ < (δ / (Real.sqrt n + 1)) * (Real.sqrt n + 1) := by
          apply mul_lt_mul_of_pos_right hε_small
          have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
          linarith
      _ = δ := by field_simp

/-! ### Mollification (Convolution) -/

/-- Mollification of f by convolution with ρ_ε: (f ⋆ ρ_ε)(x) = ∫ f(x-y) ρ_ε(y) dy -/
noncomputable def mollify (ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, f (x - y) * stdMollifierPi n ε y

/-- Mollification integrates `f (x - y)` against the product kernel in `y` with respect to volume. -/
lemma mollify_eq (ε : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mollify ε f x = ∫ y, f (x - y) * stdMollifierPi n ε y := rfl

/-- Real-valued product mollification is volume convolution with the product kernel.
The reflected argument in the defining integral gives the function-first convolution. -/
lemma mollify_eq_convolution {ε : ℝ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    mollify ε f = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (stdMollifierPi n ε) := by
  funext x
  rw [mollify_eq, convolution_mul_swap]

private lemma mollify_eq_kernel_convolution {ε : ℝ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    mollify ε f = stdMollifierPi n ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext x
  rw [mollify_eq, convolution_lsmul]
  simp only [smul_eq_mul, mul_comm]

/-- At a positive scale, mollification with the smooth, compactly supported product kernel
is smooth for every locally volume-integrable real function. -/
lemma mollify_smooth {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : LocallyIntegrable g volume) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε g) := by
  rw [mollify_eq_convolution]
  exact (stdMollifierPi_hasCompactSupport hε).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hg_int (stdMollifierPi_contDiff hε)

/-- Product mollification at a positive scale `ε` enlarges a closed-ball support bound
of radius `r` by at most `ε * Real.sqrt n` in the Euclidean norm. -/
lemma tsupport_mollify_subset_closedBall {g : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (_hr : 0 ≤ r) (hg : tsupport g ⊆ Metric.closedBall 0 r) {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollify ε g) ⊆ Metric.closedBall 0 (r + ε * Real.sqrt n) := by
  rw [mollify_eq_convolution]
  apply closure_minimal _ Metric.isClosed_closedBall
  refine (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans ?_
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
  have hy' := hg (subset_closure hy)
  have hz' := stdMollifierPi_tsupport_subset hε (subset_closure hz)
  simp only [Metric.mem_closedBall, dist_zero_right] at hy' hz' ⊢
  exact (norm_add_le y z).trans (add_le_add hy' hz')

/-- Convolution with the unit-mass product kernels converges uniformly on each compact set
for continuous functions into a complete real normed space, as the scale tends to zero from
above. -/
lemma stdMollifierPi_convolution_tendstoUniformlyOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : EuclideanSpace ℝ (Fin n) → F} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hg : Continuous g) :
    TendstoUniformlyOn
      (fun ε => stdMollifierPi n ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
      g (nhdsWithin 0 (Set.Ioi 0)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hUniform : UniformContinuousOn g (K + Metric.closedBall 0 1) :=
    (hK.add (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuousOn_iff.mp hUniform (δ / 2) (by positivity)
  have hRadius : 0 < min r 1 := lt_min hr zero_lt_one
  have hScale : Tendsto (fun ε : ℝ => ε * Real.sqrt n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [id_eq, zero_mul] using
      ((continuous_id.mul_const (Real.sqrt n)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hScale.eventually (Iio_mem_nhds hRadius)] with ε hε hSmall
  intro x hx
  have hsupp : Function.support (stdMollifierPi n ε) ⊆ Metric.ball 0 (min r 1) :=
    fun y hy => Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp (stdMollifierPi_tsupport_subset hε (subset_closure hy))).trans_lt
        hSmall)
  have hx' : x ∈ K + Metric.closedBall 0 1 :=
    Set.mem_add.mpr ⟨x, hx, 0, by simp, add_zero x⟩
  have hnear : ∀ y ∈ Metric.ball x (min r 1), dist (g y) (g x) ≤ δ / 2 := by
    intro y hy
    have hdist := Metric.mem_ball.mp hy
    have hy' : y ∈ K + Metric.closedBall 0 1 := by
      refine Set.mem_add.mpr ⟨x, hx, y - x, ?_, by abel⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] using
        (hdist.trans_le (min_le_right r 1)).le
    exact (hmod y hy' x hx' (hdist.trans_le (min_le_left r 1))).le
  rw [dist_comm]
  exact (dist_convolution_le (by positivity) hsupp (stdMollifierPi_nonneg ε hε)
    (stdMollifierPi_integral_eq_one hε) hg.aestronglyMeasurable hnear).trans_lt (by linarith)

/-- Product mollification of a continuous real function converges uniformly on each compact set
as the scale tends to zero from above. -/
lemma mollify_tendsto_uniformly_on_compact {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hg_cont : Continuous g) :
    TendstoUniformlyOn (fun ε => mollify ε g) g (nhdsWithin 0 (Set.Ioi 0)) K := by
  simpa only [mollify_eq_kernel_convolution] using
    stdMollifierPi_convolution_tendstoUniformlyOn hK hg_cont

/-- Product mollification of a continuous real function converges at every point as the scale
tends to zero from above. -/
lemma mollify_tendsto_pointwise {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε => mollify ε g x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) :=
  (mollify_tendsto_uniformly_on_compact (K := {x}) isCompact_singleton hg_cont).tendsto_at
    (Set.mem_singleton x)

/-- For a compactly supported `C¹` real function, the Fréchet derivative of product
mollification at positive scale is convolution of the kernel with the derivative function. -/
lemma fderiv_mollify_eq_convolution {g : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hg_c1 : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) :
    fderiv ℝ (mollify ε g) =
      stdMollifierPi n ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ g := by
  rw [mollify_eq_kernel_convolution]
  funext x
  have hρ_int : LocallyIntegrable (stdMollifierPi n ε) volume :=
    (stdMollifierPi_contDiff hε).continuous.locallyIntegrable
  exact (hg_supp.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hρ_int hg_c1 x).fderiv

/-- For a compactly supported `C¹` function and positive scale, evaluating the derivative
of the mollification on a vector equals mollifying the corresponding directional derivative. -/
lemma fderiv_mollify_eq_mollify_fderiv_apply {g : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hg_c1 : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mollify ε g) x v = mollify ε (fun y => fderiv ℝ g y v) x := by
  rw [fderiv_mollify_eq_convolution hε hg_c1 hg_supp, mollify_eq_kernel_convolution]
  have hρ_int : LocallyIntegrable (stdMollifierPi n ε) volume :=
    (stdMollifierPi_contDiff hε).continuous.locallyIntegrable
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hρ_int (hg_supp.fderiv ℝ)
    (hg_c1.continuous_fderiv one_ne_zero) x v

end GaussianSobolev
