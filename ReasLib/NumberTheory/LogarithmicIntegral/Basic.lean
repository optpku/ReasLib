/-
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic integrals

The Cauchy principal value excludes a symmetric neighbourhood of one.
Above one the offset integral is an ordinary primitive.
-/

open Real Set MeasureTheory Filter Topology

/-- The logarithmic integral with a symmetric cut at its singularity. -/
noncomputable def li (x : ℝ) : ℝ :=
  lim ((𝓝[>] (0 : ℝ)).map (fun ε ↦
    ∫ t in Set.diff (Set.Ioc 0 x) (Set.Ioo (1 - ε) (1 + ε)),
      1 / log t))

/-- The offset logarithmic integral, normalized to vanish at two. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in 2..x, 1 / log t


namespace Real

theorem continuousOn_one_div_log : ContinuousOn (fun t : ℝ ↦ 1 / log t) (Ioi 1) :=
  continuousOn_const.div (continuousOn_log.mono fun _ ht ↦
    (zero_lt_one.trans ht).ne') fun _ ht ↦ (log_pos ht).ne'

theorem intervalIntegrable_one_div_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t ↦ 1 / log t) volume a b :=
  (continuousOn_one_div_log.mono (ordConnected_Ioi.uIcc_subset ha hb)).intervalIntegrable

theorem intervalIntegrable_one_div_log_pow (n : ℕ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t ↦ 1 / log t ^ n) volume a b := by
  simpa only [Pi.pow_def, div_pow, one_pow] using
    ((continuousOn_one_div_log.mono (ordConnected_Ioi.uIcc_subset ha hb)).pow n).intervalIntegrable
      (μ := volume)

/-- The logarithmic integral and all the inverse log moments satisfy the
same integration by parts recurrence, in either orientation. -/
theorem integral_one_div_log_pow (n : ℕ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∫ t in a..b, 1 / log t ^ n =
      b / log b ^ n - a / log a ^ n + n * ∫ t in a..b, 1 / log t ^ (n + 1) := by
  have h := intervalIntegrable_one_div_log_pow n ha hb
  have h₂ := (intervalIntegrable_one_div_log_pow (n + 1) ha hb).const_mul (n : ℝ)
  rw [← sub_eq_iff_eq_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h h₂]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ t / log t ^ n) _ (h.sub h₂)
  intro t ht
  have ht₁ : 1 < t := (ordConnected_Ioi.uIcc_subset ha hb) ht
  have ht₀ := (zero_lt_one.trans ht₁).ne'
  have hl := (log_pos ht₁).ne'
  convert! (hasDerivAt_id t).div ((hasDerivAt_log ht₀).pow n) (pow_ne_zero n hl) using 1
  cases n with
  | zero => simp
  | succ k =>
    simp only [id_eq, Nat.succ_sub_one, Pi.pow_apply, pow_succ]
    field_simp

/-- Split an inverse logarithmic moment at the square root of its upper
endpoint. The bound also covers intervals starting above that point. -/
theorem integral_one_div_log_pow_lt (n : ℕ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / log t ^ n <
      √b / log a ^ n + 2 ^ n * b / log b ^ n := by
  have hb := ha.trans_le hab
  have hb₀ := zero_lt_one.trans hb
  let m := max a (√b)
  have ham : a ≤ m := le_max_left ..
  have hmb : m ≤ b := max_le hab (sqrt_le_self_iff.mpr (.inr hb.le))
  have hm := ha.trans_le ham
  have h₁ := intervalIntegrable_one_div_log_pow n ha hm
  have h₂ := intervalIntegrable_one_div_log_pow n hm hb
  have ht {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
      ∫ t in u..v, 1 / log t ^ n ≤ (v - u) / log u ^ n := by
    have hi := intervalIntegrable_one_div_log_pow n hu (hu.trans_le huv)
    have h : ∀ t ∈ Icc u v, 1 / log t ^ n ≤ 1 / log u ^ n :=
      fun t h ↦ one_div_le_one_div_of_le (pow_pos (log_pos hu) _)
        (pow_le_pow_left₀ (log_pos hu).le (log_le_log (zero_lt_one.trans hu) h.1) _)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] using
      intervalIntegral.integral_mono_on huv hi intervalIntegrable_const h
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  apply add_lt_add_of_lt_of_le
  · refine (ht ha ham).trans_lt (div_lt_div_of_pos_right ?_ (pow_pos (log_pos ha) n))
    exact sub_lt_iff_lt_add.mpr (max_lt (by linarith [sqrt_pos_of_pos hb₀]) (by linarith))
  · refine (ht hm hmb).trans ?_
    have hlog : log b / 2 ≤ log m := by
      rw [← log_sqrt hb₀.le]
      exact log_le_log (sqrt_pos_of_pos hb₀) (le_max_right ..)
    calc
      _ ≤ b / (log b / 2) ^ n := by
        refine (div_le_div_of_nonneg_right (sub_le_self b (zero_lt_one.trans hm).le)
          (pow_pos (log_pos hm) _).le).trans ?_
        have h₀ := half_pos (log_pos hb)
        exact div_le_div_of_nonneg_left hb₀.le (pow_pos h₀ _) (pow_le_pow_left₀ h₀.le hlog _)
      _ = _ := by rw [div_pow, div_div_eq_mul_div, mul_comm]
/-- The first two orders in an inverse-logarithm integral estimate. The remainder
bound follows from the estimate obtained by splitting the interval at √b. -/
theorem integral_one_div_log_pow_lt_of_parts (n : ℕ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / log t ^ n <
      b / log b ^ n + n * (√b / log a ^ (n + 1) + 2 ^ (n + 1) * b / log b ^ (n + 1)) := by
  rw [integral_one_div_log_pow n ha (ha.trans_le hab)]
  exact add_lt_add_of_lt_of_le
    (sub_lt_self _ (div_pos (zero_lt_one.trans ha) (pow_pos (log_pos ha) _)))
    (mul_le_mul_of_nonneg_left (integral_one_div_log_pow_lt (n + 1) ha hab).le (by positivity))

/-- Integrability of a constant multiple on an interval strictly above one. -/
theorem integrableOn_const_div_log_pow (A : ℝ) (n : ℕ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntegrableOn (fun t ↦ A / log t ^ n) (Icc a b) volume := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    (intervalIntegrable_one_div_log_pow n ha (ha.trans_le hab))
  simpa only [IntegrableOn, ← mul_div_assoc, mul_one] using hi.const_mul A

/-- Integrating a uniformly bounded numerator against an inverse log power. -/
theorem integral_div_log_pow_le (n : ℕ) {a b A : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hA : 0 ≤ A)
    (hf : IntegrableOn (fun t ↦ f t / log t ^ n) (Icc a b) volume)
    (h : ∀ t ∈ Icc a b, f t ≤ A) :
    ∫ t in Icc a b, f t / log t ^ n ≤
      A * (b / log b ^ n + n * (√b / log a ^ (n + 1) + 2 ^ (n + 1) * b / log b ^ (n + 1))) := by
  refine (setIntegral_mono_on hf (integrableOn_const_div_log_pow A n ha hab)
    measurableSet_Icc ?_).trans ?_
  · intro t ht
    exact div_le_div_of_nonneg_right (h t ht) (pow_nonneg (log_pos (ha.trans_le ht.1)).le n)
  · simp_rw [div_eq_mul_one_div A, MeasureTheory.integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact mul_le_mul_of_nonneg_left (integral_one_div_log_pow_lt_of_parts n ha hab).le hA


end Real

/-- The logarithmic integral grows between its two endpoint tangents. -/
theorem Li.sub_mem_Icc {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Li b - Li a ∈ Icc ((b - a) * (1 / log b)) ((b - a) * (1 / log a)) := by
  have h := intervalIntegrable_one_div_log ha (ha.trans_le hab)
  have h₂ := intervalIntegrable_one_div_log (a := 2) (by norm_num) ha
  unfold Li
  rw [← intervalIntegral.integral_add_adjacent_intervals h₂ h, add_sub_cancel_left]
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := 1 / log b)) h
        fun t ht ↦ one_div_le_one_div_of_le (log_pos (ha.trans_le ht.1))
          (log_le_log (zero_lt_one.trans (ha.trans_le ht.1)) ht.2)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab h (intervalIntegrable_const (c := 1 / log a))
        fun t ht ↦ one_div_le_one_div_of_le (log_pos ha)
          (log_le_log (zero_lt_one.trans ha) ht.1)

theorem Li.strictMonoOn : StrictMonoOn Li (Ioi 1) := by
  intro a ha b hb hab
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hab) (one_div_pos.mpr (log_pos hb))).trans_le
    (Li.sub_mem_Icc ha hab.le).1)

/-- Integrability up to the zero endpoint on the lower branch. -/
theorem Real.intervalIntegrable_one_div_log_below {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    IntervalIntegrable (fun t ↦ 1 / log t) volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (Measurable.aestronglyMeasurable (by fun_prop)) (1 / -log x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_one_div, abs_of_neg (log_neg ht.1 (ht.2.trans_lt hx'))]
  exact one_div_le_one_div_of_le (neg_pos.mpr (log_neg hx hx')) (neg_le_neg (log_le_log ht.1 ht.2))

/-- Split the truncated principal value into the two ordinary branches. -/
theorem li.truncate_eq {x ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hx : 1 + ε ≤ x) :
    ∫ t in Ioc 0 x \ Ioo (1 - ε) (1 + ε), 1 / log t =
      (∫ t in (0 : ℝ)..(1 - ε), 1 / log t) + ∫ t in (1 + ε)..x, 1 / log t := by
  have ha := sub_pos.mpr hε'
  have hb := lt_add_of_pos_right (1 : ℝ) hε
  have hl := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
    (intervalIntegrable_one_div_log_below ha (sub_lt_self _ hε))
  have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
    (intervalIntegrable_one_div_log hb (hb.trans_le hx))
  rw [show Ioc 0 x \ Ioo (1 - ε) (1 + ε) = Ioc 0 (1 - ε) ∪ Icc (1 + ε) x by grind,
    setIntegral_union (by grind) measurableSet_Icc hl hr,
    intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le hx,
    integral_Icc_eq_integral_Ioc]
