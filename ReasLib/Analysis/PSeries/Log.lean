/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import ReasLib.Analysis.SumIntegralComparisons

/-!
# Logarithmically weighted harmonic series and tail integrals

Condensation converts a logarithmic weight into an ordinary p-series.
A bound on partial sums lets any nonnegative sequence replace the numerator.
Substituting the logarithm evaluates the continuous tail and gives a
corresponding little-o estimate for vector-valued integrals.
-/

public section

open Filter MeasureTheory Asymptotics

namespace Real

/-- A nonnegative sequence of bounded mean is summable with any
logarithmic harmonic weight of order greater than one. -/
theorem summable_div_nat_mul_log_rpow_of_sum_range_le
    {a : ℕ → ℝ} {C β : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ C * n) (hβ : 1 < β) :
    Summable (fun n : ℕ ↦ a n / (n * log n ^ β)) := by
  let w (n : ℕ) := 1 / ((max n 2 : ℕ) * log (max n 2 : ℕ) ^ β)
  have hw₀ : 0 ≤ w := by
    intro n
    have hn : (1 : ℝ) ≤ (max n 2 : ℕ) := by exact_mod_cast (show 1 ≤ max n 2 by omega)
    exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
      (rpow_nonneg (log_nonneg hn) _))
  have hw : Antitone w := by
    intro m n hmn
    have hm : (1 : ℝ) < (max m 2 : ℕ) := by exact_mod_cast (show 1 < max m 2 by omega)
    have hmn' : ((max m 2 : ℕ) : ℝ) ≤ (max n 2 : ℕ) := by exact_mod_cast (show max m 2 ≤ max n 2 by omega)
    have hmp := log_pos hm
    exact one_div_le_one_div_of_le (mul_pos (zero_lt_one.trans hm) (rpow_pos_of_pos hmp _))
      (mul_le_mul hmn' (rpow_le_rpow hmp.le (log_le_log (by positivity) hmn')
        (zero_lt_one.trans hβ).le) (rpow_nonneg hmp.le _) (Nat.cast_nonneg _))
  have hs : Summable w := by
    refine (summable_condensed_iff_of_nonneg (fun n ↦ hw₀ n)
      (fun _ _ _ hmn ↦ hw hmn)).mp ?_
    have hp := (Real.summable_one_div_nat_rpow.mpr hβ).div_const (log 2 ^ β)
    refine hp.congr_atTop ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he : 2 ≤ (2 : ℕ) ^ n := by simpa using pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hn
    simp only [w, max_eq_left he, Nat.cast_pow, Nat.cast_ofNat, log_pow,
      mul_rpow (Nat.cast_nonneg n) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    field_simp
  have hC : 0 ≤ C := (ha 0).trans (by simpa using h 1)
  have hs' : Summable (fun n ↦ a n * w n) := by
    refine summable_of_sum_range_le (fun n ↦ mul_nonneg (ha n) (hw₀ n))
      (c := C * ∑' n, w n) (fun n ↦ ?_)
    have hc (m : ℕ) : ∑ i ∈ Finset.range m, a i ≤ ∑ _i ∈ Finset.range m, C :=
      by simpa [mul_comm] using h m
    refine (Finset.sum_range_mul_le_of_sum_range_le hc hw hw₀ n).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun n _ ↦ hw₀ n)) hC
  refine hs'.congr_atTop ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [w, max_eq_left hn, div_eq_mul_inv, one_mul]

/-- The continuous logarithmic harmonic weight is integrable for every order above one. -/
theorem integrableOn_one_div_mul_log_rpow {a β : ℝ} (ha : 1 < a) (hβ : 1 < β) :
    IntegrableOn (fun x ↦ 1 / (x * log x ^ β)) (Set.Ioi a) := by
  have h := (integrableOn_comp_log_Ioi (fun y ↦ y ^ (-β)) (zero_lt_one.trans ha)).mpr
    (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hβ) (log_pos ha))
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  change x⁻¹ • log x ^ (-β) = _
  rw [smul_eq_mul, rpow_neg (log_pos (ha.trans hx)).le, one_div, mul_inv]

/-- Exact tail obtained by substituting the logarithm. -/
theorem integral_Ioi_one_div_mul_log_rpow {a β : ℝ} (ha : 1 < a) (hβ : 1 < β) :
    ∫ x in Set.Ioi a, 1 / (x * log x ^ β) = log a ^ (1 - β) / (β - 1) := by
  rw [← neg_div_neg_eq, show -(β - 1) = -β + 1 by ring, show 1 - β = -β + 1 by ring,
    ← integral_Ioi_rpow_of_lt (neg_lt_neg hβ) (log_pos ha),
    ← integral_comp_log_Ioi _ (zero_lt_one.trans ha)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [smul_eq_mul, rpow_neg (log_pos (ha.trans hx)).le, one_div, mul_inv]

end Real

open Real

/-- Integrating a logarithmic harmonic weight loses one logarithmic order.
The result also applies to vector-valued error terms. -/
theorem Asymptotics.IsLittleO.integral_Ioi_log_rpow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {β : ℝ} (hβ : 0 < β)
    (hf : f =o[atTop] fun t : ℝ ↦ 1 / (t * log t ^ (β + 1))) :
    (fun x ↦ ∫ t in Set.Ioi x, f t) =o[atTop] fun x ↦ 1 / log x ^ β := by
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨T, hT⟩ := eventually_atTop.mp (isLittleO_iff.mp hf (mul_pos hε hβ))
  have hp : 1 < β + 1 := by linarith
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (1 : ℝ)] with x hx hx'
  refine (norm_integral_le_of_norm_le
    ((integrableOn_one_div_mul_log_rpow hx' hp).const_mul (ε * β)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := hx'.trans ht
    have := log_pos ht'
    simpa only [Real.norm_eq_abs, abs_of_pos (by positivity :
      0 < 1 / (t * log t ^ (β + 1)))] using hT t (hx.trans ht.le)
  have := log_pos hx'
  rw [integral_const_mul, integral_Ioi_one_div_mul_log_rpow hx' hp, add_sub_cancel_right,
    show 1 - (β + 1) = -β by ring, rpow_neg this.le, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  field
