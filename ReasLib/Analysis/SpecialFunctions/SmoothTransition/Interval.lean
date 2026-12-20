/-
Source: https://github.com/openai/math
Integration reference: https://github.com/qinz1yang/differential-geometry
-/

/-
Adapted from the OpenAI Navier–Stokes formalization in openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/
module

public import ReasLib.Analysis.SpecialFunctions.SmoothTransitionBounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smooth steps, pulses and cutoffs on intervals

Scaling the smooth transition to an interval gives a monotone step and a smooth
unit-mass pulse. A pair of reflected steps gives a compactly supported cutoff.
The two terms in its derivative have opposite signs, so the larger of the
individual slope bounds also bounds the cutoff, even when the ramps overlap.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Real

namespace smoothTransition

theorem integral_zero_one : (∫ x in (0 : ℝ)..1, smoothTransition x) = 1 / 2 := by
  have hcont : IntervalIntegrable smoothTransition MeasureTheory.volume 0 1 :=
    smoothTransition.continuous.intervalIntegrable 0 1
  have hchange :
      (∫ x in (0 : ℝ)..1, smoothTransition (1 - x)) =
        ∫ x in (0 : ℝ)..1, smoothTransition x := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (f := smoothTransition) (a := (0 : ℝ)) (b := 1) 1)
  simp_rw [one_sub] at hchange
  rw [intervalIntegral.integral_sub intervalIntegrable_const hcont] at hchange
  norm_num at hchange ⊢
  linarith

end smoothTransition

/-- A smooth step from zero at `a` to one at `b`, for `a < b`. -/
def smoothStep (a b t : ℝ) : ℝ := smoothTransition ((t - a) / (b - a))

theorem smoothStep.contDiff (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem smoothStep.integral_eq_half (a b : ℝ) :
    (∫ x in a..b, smoothStep a b x) = (b - a) / 2 := by
  unfold smoothStep
  by_cases hab : b = a
  · subst b
    simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab
    rw [intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => smoothTransition (x / (b - a))) a]
    rw [intervalIntegral.integral_comp_div smoothTransition hba]
    simp only [sub_self, zero_div, div_self hba, smoothTransition.integral_zero_one, smul_eq_mul]
    ring

theorem smoothStep.integral_one_sub (a b : ℝ) :
    (∫ x in a..b, 1 - smoothStep a b x) = (b - a) / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((smoothStep.contDiff a b).continuous.intervalIntegrable a b),
    smoothStep.integral_eq_half, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem smoothStep.mem_Icc (a b t : ℝ) : smoothStep a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem smoothStep.one_sub_mem_Icc (a b t : ℝ) : 1 - smoothStep a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (smoothStep.mem_Icc a b t).2, sub_le_self _ (smoothStep.mem_Icc a b t).1⟩

theorem smoothStep.monotone {a b : ℝ} (hab : a < b) : Monotone (smoothStep a b) := by
  intro s t hst
  exact smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hst _) (sub_pos.mpr hab).le)

theorem smoothStep.eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    smoothStep a b t = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)

theorem smoothStep.eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    smoothStep a b t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr
    (sub_le_sub_right ht a))

theorem smoothStep.lt_one {a b t : ℝ} (hab : a < b) (ht : t < b) :
    smoothStep a b t < 1 :=
  smoothTransition.lt_one_of_lt_one ((div_lt_one (sub_pos.mpr hab)).mpr
    (sub_lt_sub_right ht a))

theorem smoothStep.eq_unit (a δ t : ℝ) :
    smoothStep a (a + δ) t = smoothStep 0 1 ((t - a) / δ) := by
  simp [smoothStep]

/-- The unit-mass pulse obtained by differentiating a smooth step. -/
def smoothPulse (a b : ℝ) : ℝ → ℝ := deriv (smoothStep a b)

theorem smoothStep.hasDerivAt (a b t : ℝ) :
    HasDerivAt (smoothStep a b) (smoothPulse a b t) t :=
  ((smoothStep.contDiff a b).differentiable (by simp) _).hasDerivAt

theorem smoothPulse.contDiff (a b : ℝ) : ContDiff ℝ ∞ (smoothPulse a b) :=
  (contDiff_infty_iff_deriv.mp (smoothStep.contDiff a b)).2

theorem smoothPulse.nonneg {a b : ℝ} (hab : a < b) (t : ℝ) :
    0 ≤ smoothPulse a b t := (smoothStep.monotone hab).deriv_nonneg

theorem smoothPulse.eq_div (a b t : ℝ) :
    smoothPulse a b t = deriv smoothTransition ((t - a) / (b - a)) / (b - a) := by
  have hinner : HasDerivAt (fun s : ℝ => (s - a) / (b - a))
      (1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have houter := ((show ContDiff ℝ ∞ smoothTransition from
    smoothTransition.contDiff).differentiable (by simp) ((t - a) / (b - a))).hasDerivAt
  simpa only [smoothPulse, smoothStep, div_eq_mul_inv, one_mul] using!
    (houter.comp t hinner).deriv

theorem smoothPulse.eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    smoothPulse a b t = 0 := by
  rw [eq_div, smoothTransition.deriv_zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le), zero_div]

theorem smoothPulse.eq_zero_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    smoothPulse a b t = 0 := by
  rw [eq_div, smoothTransition.deriv_zero_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right ht a)), zero_div]

theorem smoothPulse.support_subset {a b : ℝ} (hab : a < b) :
    Function.support (smoothPulse a b) ⊆ Ioo a b := by
  intro t ht
  exact ⟨lt_of_not_ge (fun h => ht (eq_zero_of_le hab h)),
    lt_of_not_ge (fun h => ht (eq_zero_of_ge hab h))⟩

theorem smoothPulse.hasCompactSupport {a b : ℝ} (hab : a < b) :
    HasCompactSupport (smoothPulse a b) := by
  apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal ((support_subset hab).trans Ioo_subset_Icc_self) isClosed_Icc

theorem smoothPulse.le_two_div {a b : ℝ} (hab : a < b) (t : ℝ) :
    smoothPulse a b t ≤ 2 / (b - a) := by
  rw [eq_div]
  exact div_le_div_of_nonneg_right (smoothTransition.deriv_le_two _) (sub_pos.mpr hab).le

theorem smoothPulse.integral_eq_one {a b l r : ℝ} (hab : a < b) (hl : l ≤ a) (hr : b ≤ r) :
    (∫ t in l..r, smoothPulse a b t) = 1 := by
  rw [smoothPulse, intervalIntegral.integral_deriv_eq_sub]
  · rw [smoothStep.eq_one hab hr, smoothStep.eq_zero hab hl, sub_zero]
  · intro t _
    exact (smoothStep.contDiff a b).differentiable (by simp) t
  · exact (smoothPulse.contDiff a b).continuous.intervalIntegrable _ _

theorem smoothPulse.integral_univ {a b : ℝ} (hab : a < b) :
    (∫ t, smoothPulse a b t) = 1 := by
  have hz : ∀ t, t ∉ Icc a b → smoothPulse a b t = 0 :=
    fun _ ht => not_ne_iff.mp (fun h => ht (Ioo_subset_Icc_self (support_subset hab h)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  exact integral_eq_one hab le_rfl le_rfl

theorem smoothStep.exists_bound_iteratedDeriv_unit (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ i ≤ m, ∀ t, |iteratedDeriv i (smoothStep 0 1) t| ≤ C := by
  obtain ⟨B, _, hB⟩ := (smoothPulse.hasCompactSupport zero_lt_one).exists_bound_iteratedFDeriv
    (smoothPulse.contDiff 0 1) m
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro i hi t
  cases i with
  | zero =>
    simpa only [iteratedDeriv_zero, abs_of_nonneg (smoothStep.mem_Icc 0 1 t).1] using
      (smoothStep.mem_Icc 0 1 t).2.trans (le_max_left 1 B)
  | succ i =>
    rw [iteratedDeriv_succ']
    have hb := hB i (by omega) t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
    exact hb.trans (le_max_right _ _)

theorem smoothStep.iteratedDeriv_eq (a b t : ℝ) (n : ℕ) :
    iteratedDeriv n (smoothStep a b) t =
      (b - a)⁻¹ ^ n * iteratedDeriv n (smoothStep 0 1) ((b - a)⁻¹ * (t - a)) := by
  have he : smoothStep a b =
      fun t => smoothStep 0 1 ((b - a)⁻¹ * (t - a)) := by
    funext t
    simp only [smoothStep, sub_zero, div_eq_mul_inv, inv_one, mul_one]
    rw [mul_comm]
  rw [he]
  have hshift := congrFun (iteratedDeriv_comp_sub_const (n := n)
    (f := fun u => smoothStep 0 1 ((b - a)⁻¹ * u)) (s := a)) t
  have hscale := congrFun (iteratedDeriv_comp_const_mul (n := n)
    ((smoothStep.contDiff 0 1).of_le (by simp)) ((b - a)⁻¹)) (t - a)
  exact hshift.trans hscale

theorem smoothStep.abs_iteratedDeriv_le {C : ℝ} {m : ℕ}
    (hC : ∀ i ≤ m, ∀ t, |iteratedDeriv i (smoothStep 0 1) t| ≤ C)
    (a b t : ℝ) {n : ℕ} (hn : n ≤ m) :
    |iteratedDeriv n (smoothStep a b) t| ≤ |(b - a)⁻¹| ^ n * C := by
  rw [smoothStep.iteratedDeriv_eq, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hC n hn _) (pow_nonneg (abs_nonneg _) n)

/-- The product of an increasing smooth step and a reflected smooth step. -/
def smoothWindow (a b c d t : ℝ) : ℝ :=
  smoothStep a b t * smoothStep (-d) (-c) (-t)

theorem smoothWindow.contDiff (a b c d : ℝ) : ContDiff ℝ ∞ (smoothWindow a b c d) :=
  (smoothStep.contDiff a b).mul ((smoothStep.contDiff (-d) (-c)).comp contDiff_neg)

theorem smoothWindow.mem_Icc (a b c d t : ℝ) : smoothWindow a b c d t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ha, hb⟩ := smoothStep.mem_Icc a b t
  obtain ⟨hc, hd⟩ := smoothStep.mem_Icc (-d) (-c) (-t)
  exact ⟨mul_nonneg ha hc, (mul_le_of_le_one_right ha hd).trans hb⟩

theorem smoothWindow.eq_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∈ Icc b c) : smoothWindow a b c d t = 1 := by
  rw [smoothWindow, smoothStep.eq_one hab ht.1,
    smoothStep.eq_one (neg_lt_neg hcd) (neg_le_neg ht.2), one_mul]

theorem smoothWindow.eq_zero_of_le {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) :
    smoothWindow a b c d t = 0 := by
  simp [smoothWindow, smoothStep.eq_zero hab ht]

theorem smoothWindow.eq_zero_of_ge {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) :
    smoothWindow a b c d t = 0 := by
  simp [smoothWindow, smoothStep.eq_zero (neg_lt_neg hcd) (neg_le_neg ht)]

theorem smoothWindow.support_subset {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Function.support (smoothWindow a b c d) ⊆ Ioo a d := by
  intro t ht
  exact ⟨lt_of_not_ge (fun h => ht (eq_zero_of_le hab h)),
    lt_of_not_ge (fun h => ht (eq_zero_of_ge hcd h))⟩

theorem smoothWindow.tsupport_subset {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    tsupport (smoothWindow a b c d) ⊆ Icc a d :=
  closure_minimal ((support_subset hab hcd).trans Ioo_subset_Icc_self) isClosed_Icc

theorem smoothWindow.hasCompactSupport {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    HasCompactSupport (smoothWindow a b c d) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_subset hab hcd)

theorem smoothWindow.abs_deriv_le {a b c d : ℝ} (hab : a < b) (hcd : c < d) (t : ℝ) :
    |deriv (smoothWindow a b c d) t| ≤ max (2 / (b - a)) (2 / (d - c)) := by
  have hl := smoothStep.hasDerivAt a b t
  have hr := (smoothStep.hasDerivAt (-d) (-c) (-t)).comp t (hasDerivAt_id t).neg
  have hd : HasDerivAt (smoothWindow a b c d)
      (smoothPulse a b t * smoothStep (-d) (-c) (-t) +
       smoothStep a b t * (smoothPulse (-d) (-c) (-t) * -1)) t := hl.mul hr
  rw [hd.deriv, mul_neg_one, mul_neg, ← sub_eq_add_neg]
  obtain ⟨hl₀, hl₁⟩ := smoothStep.mem_Icc a b t
  obtain ⟨hr₀, hr₁⟩ := smoothStep.mem_Icc (-d) (-c) (-t)
  have hpl := smoothPulse.nonneg hab t
  have hpr := smoothPulse.nonneg (neg_lt_neg hcd) (-t)
  have hpr' := smoothPulse.le_two_div (neg_lt_neg hcd) (-t)
  rw [neg_sub_neg] at hpr'
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (mul_nonneg hl₀ hpr)).trans (le_max_of_le_left
      ((mul_le_of_le_one_right hpl hr₁).trans (smoothPulse.le_two_div hab t))),
     (sub_le_self _ (mul_nonneg hpl hr₀)).trans (le_max_of_le_right
      ((mul_le_of_le_one_left hpr hl₁).trans hpr'))⟩

/-- Smoothly cut off the affine function `c - t` between `a` and `b`.
When `a < b ≤ c` this function decreases strictly until it vanishes. -/
def smoothTaper (a b c t : ℝ) : ℝ := (1 - smoothStep a b t) * (c - t)

namespace smoothTaper

variable {a b c t : ℝ}

theorem contDiff (a b c : ℝ) : ContDiff ℝ ∞ (smoothTaper a b c) :=
  (contDiff_const.sub (smoothStep.contDiff a b)).mul (contDiff_const.sub contDiff_id)

theorem eq_sub (hab : a < b) (ht : t ≤ a) : smoothTaper a b c t = c - t := by
  rw [smoothTaper, smoothStep.eq_zero hab ht, sub_zero, one_mul]

theorem eq_zero (hab : a < b) (ht : b ≤ t) : smoothTaper a b c t = 0 := by
  rw [smoothTaper, smoothStep.eq_one hab ht, sub_self, zero_mul]

theorem pos (hab : a < b) (hbc : b ≤ c) (ht : t < b) : 0 < smoothTaper a b c t :=
  mul_pos (sub_pos.mpr (smoothStep.lt_one hab ht)) (sub_pos.mpr (ht.trans_le hbc))

theorem deriv_eq (a b c t : ℝ) :
    deriv (smoothTaper a b c) t =
      -smoothPulse a b t * (c - t) + (1 - smoothStep a b t) * (-1) := by
  exact (((smoothStep.hasDerivAt a b t).const_sub 1).mul ((hasDerivAt_id t).const_sub c)).deriv

theorem deriv_neg (hab : a < b) (hbc : b ≤ c) (ht : t < b) :
    deriv (smoothTaper a b c) t < 0 := by
  rw [deriv_eq]
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (smoothPulse.nonneg hab t))
      (sub_nonneg.mpr (ht.le.trans hbc)))
    (mul_neg_of_pos_of_neg (sub_pos.mpr (smoothStep.lt_one hab ht)) neg_one_lt_zero)

theorem deriv_nonpos (hab : a < b) (hbc : b ≤ c) (t : ℝ) :
    deriv (smoothTaper a b c) t ≤ 0 := by
  rcases lt_or_ge t b with ht | ht
  · exact (deriv_neg hab hbc ht).le
  · simp [deriv_eq, smoothStep.eq_one hab ht, smoothPulse.eq_zero_of_ge hab ht]

theorem eq_zero_of_deriv_eq_zero (hab : a < b) (hbc : b ≤ c)
    (h : deriv (smoothTaper a b c) t = 0) : smoothTaper a b c t = 0 :=
  eq_zero hab (le_of_not_gt fun ht => (deriv_neg hab hbc ht).ne h)

theorem strictAntiOn (hab : a < b) (hbc : b ≤ c) : StrictAntiOn (smoothTaper a b c) (Iio b) := by
  apply strictAntiOn_of_deriv_neg (convex_Iio b) (contDiff a b c).continuous.continuousOn
  intro x hx
  exact deriv_neg hab hbc (show x ∈ Iio b from interior_subset hx)

end smoothTaper

end Real
