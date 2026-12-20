/-
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
-/

import Architect
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Two incomplete gamma formulas from Fiori–Kadiri–Swidinsky, Remark 2.6. -/

open Real MeasureTheory

namespace FKS

noncomputable def _root_.Real.Gamma.incomplete (s : ℝ) (x : ℝ) : ℝ :=
    ∫ t in Set.Ioi x, exp (-t) * t ^ (s - 1)

noncomputable def _root_.Complex.Gamma.incomplete (s : ℂ) (x : ℝ) : ℂ :=
    ∫ t in Set.Ioi x, exp (-t) * t ^ (s - 1)


@[blueprint
  "fks-remark-2-6-a"
  (title := "FKS Remark 2-6-a")
  (statement := /-- $\Gamma(3,x) = (x^2 + 2(x+1)) e^{-x}$. -/)]
theorem remark_2_6_a (x : ℝ) (hx : 0 ≤ x) :
    Gamma.incomplete 3 x = (x ^ 2 + 2 * (x + 1)) * exp (-x) := by
  have integrableOn_Ioi (s : ℝ) {a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
      IntegrableOn (fun t ↦ exp (-t) * t ^ (s - 1)) (Set.Ioi a) :=
    (GammaIntegral_convergent hs).mono_set (Set.Ioi_subset_Ioi ha)
  have recurrence (s : ℝ) (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
      Gamma.incomplete (s + 1) y = y ^ s * exp (-y) + s * Gamma.incomplete s y := by
    unfold Gamma.incomplete
    conv_lhs => arg 2; intro t; rw [mul_comm]
    norm_num
    rw [integral_Ioi_mul_deriv_eq_deriv_mul (u := fun t ↦ t ^ s) (v := fun t ↦ -exp (-t))
        (u' := fun t ↦ s * t ^ (s - 1)) (v' := fun t ↦ exp (-t))
        (a' := -y ^ s * exp (-y)) (b' := 0)]
    · ring_nf
      simp [sub_eq_add_neg, integral_neg, ← integral_const_mul, mul_assoc, mul_comm]
    · exact fun t ht ↦ hasDerivAt_rpow_const (by grind)
    · exact fun t _ ↦ by convert! (hasDerivAt_neg t).exp.neg using 1; norm_num
    · simpa [mul_comm] using! integrableOn_Ioi (s + 1) (by grind) (by grind : 0 ≤ y)
    · refine ((integrableOn_Ioi s hs hy).const_mul (-s)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; norm_num; ring
    · convert Filter.Tendsto.mul
        (Filter.Tendsto.rpow (Filter.tendsto_id.mono_left inf_le_left) tendsto_const_nhds _)
        (Filter.Tendsto.neg (continuous_exp.continuousAt.tendsto.comp
          (Filter.Tendsto.neg (Filter.tendsto_id.mono_left inf_le_left)))) using 1 <;> aesop
    · have h_lim : Filter.Tendsto (fun t : ℝ ↦ t ^ s * exp (-t)) Filter.atTop (nhds 0) := by
        apply squeeze_zero_norm' _ (tendsto_pow_mul_exp_neg_atTop_nhds_zero ⌈s⌉₊)
        filter_upwards [Filter.eventually_gt_atTop 1] with t ht
        rw [norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (by simpa using rpow_le_rpow_of_exponent_le ht.le <| Nat.le_ceil s) (by positivity)
      convert h_lim.neg using 2 <;> norm_num
  rw [show (3 : ℝ) = 2 + 1 by norm_num, recurrence 2 (by norm_num) hx,
      show (2 : ℝ) = 1 + 1 by norm_num, recurrence 1 (by norm_num) hx]
  norm_num [Gamma.incomplete, integral_exp_neg_Ioi x]; ring

@[blueprint
  "fks-remark-2-6-b"
  (title := "FKS Remark 2-6-b")
  (statement := /-- For $s>1$, one has $\Gamma(s,x) \sim x^{s-1} e^{-x}$. -/)]
theorem remark_2_6_b (s : ℝ) (h : s > 1) :
    Filter.Tendsto (fun x ↦ Gamma.incomplete s x / (x ^ (s - 1) * exp (-x)))
      Filter.atTop (nhds 1) := by
  unfold Gamma.incomplete
  have h_eq : ∀ x > 0, ∫ t in Set.Ioi x, Real.exp (-t) * t ^ (s - 1) = x ^ (s - 1) * Real.exp (-x) * ∫ u in Set.Ioi 0, Real.exp (-u) * (1 + u / x) ^ (s - 1) := by
    intro x hx_pos
    have h_eq : ∫ t in Set.Ioi x, Real.exp (-t) * t ^ (s - 1) = ∫ u in Set.Ioi 0, Real.exp (-(x + u)) * (x + u) ^ (s - 1) := by
      rw [ ← MeasureTheory.integral_indicator ( measurableSet_Ioi ), ← MeasureTheory.integral_indicator ( measurableSet_Ioi ) ]
      simp +decide only [Set.indicator, Set.mem_Ioi, neg_add_rev]
      rw [ ← MeasureTheory.integral_add_right_eq_self _ x ] ; congr ; ext y ; split_ifs <;> ring_nf <;> aesop
    rw [ h_eq, ← MeasureTheory.integral_const_mul ] ; refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_ ; rw [ show x + u = x * ( 1 + u / x ) by rw [ mul_add, mul_div_cancel₀ _ hx_pos.ne' ] ; ring ] ; rw [ Real.mul_rpow ( by positivity ) ( by linarith [ hu.out, div_nonneg hu.out.le hx_pos.le ] ) ] ; ring_nf
    norm_num [ sub_eq_add_neg, Real.exp_add, mul_assoc, mul_comm x, hx_pos.ne' ] ; ring
  have h_conv : Filter.Tendsto (fun x => ∫ u in Set.Ioi 0, Real.exp (-u) * (1 + u / x) ^ (s - 1)) Filter.atTop (nhds (∫ u in Set.Ioi 0, Real.exp (-u))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp ( -u ) * ( 1 + u ) ^ ( s - 1 )) ?_ ?_ ?_ ?_
    · filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ( by exact Measurable.pow_const ( by exact measurable_const.add ( measurable_id'.div_const _ ) ) _ ) )
    · filter_upwards [ Filter.eventually_gt_atTop 1 ] with n hn
      filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.rpow_nonneg ( by linarith [ hx.out, div_nonneg hx.out.le ( by linarith : 0 ≤ n ) ] ) _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( Real.rpow_le_rpow ( by linarith [ hx.out, div_nonneg hx.out.le ( by linarith : 0 ≤ n ) ] ) ( by linarith [ hx.out, div_le_self hx.out.le ( by linarith : 1 ≤ n ) ] ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt )
    · have h_conv : MeasureTheory.IntegrableOn (fun u => Real.exp (-u) * (1 + u) ^ (s - 1)) (Set.Ioi 0) := by
        have : MeasureTheory.IntegrableOn (fun u => Real.exp (-u) * (1 + u) ^ (s - 1)) (Set.Ioi 1) := by
          have : MeasureTheory.IntegrableOn (fun u => Real.exp (-u) * (2 * u) ^ (s - 1)) (Set.Ioi 1) := by
            have : MeasureTheory.IntegrableOn (fun u => Real.exp (-u) * u ^ (s - 1)) (Set.Ioi 1) := by
              have h_conv : ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (s - 1) = Real.Gamma s := by
                rw [ Real.Gamma_eq_integral ( by linarith ) ]
              exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_conv; rw [ MeasureTheory.integral_undef h_conv ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one )
            have : MeasureTheory.IntegrableOn (fun u => Real.exp (-u) * u ^ (s - 1) * 2 ^ (s - 1)) (Set.Ioi 1) := by
              exact this.mul_const _
            exact this.congr_fun ( fun u hu => by rw [ Real.mul_rpow ( by positivity ) ( by linarith [ hu.out ] ) ] ; ring ) measurableSet_Ioi
          refine this.mono' ?_ ?_
          · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ( by exact Measurable.pow_const ( measurable_const.add measurable_id' ) _ ) )
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with u hu using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.rpow_nonneg ( by linarith [ hu.out ] ) _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( Real.rpow_le_rpow ( by linarith [ hu.out ] ) ( by linarith [ hu.out ] ) ( by linarith [ hu.out ] ) ) ( Real.exp_pos _ |> le_of_lt )
        have : MeasureTheory.IntegrableOn (fun u => Real.exp (-u) * (1 + u) ^ (s - 1)) (Set.Ioc 0 1) := by
          exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun u hu => by exact ContinuousAt.mul ( Real.continuous_exp.continuousAt.comp <| ContinuousAt.neg continuousAt_id ) <| ContinuousAt.rpow ( continuousAt_const.add continuousAt_id ) continuousAt_const <| Or.inl <| by linarith [ hu.1 ] ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self
        convert MeasureTheory.IntegrableOn.union this ‹IntegrableOn ( fun u => Real.exp ( -u ) * ( 1 + u ) ^ ( s - 1 ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num
      exact h_conv
    · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using le_trans ( Filter.Tendsto.mul tendsto_const_nhds <| Filter.Tendsto.rpow ( tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop Filter.tendsto_id ) tendsto_const_nhds <| Or.inl <| by linarith [ hx.out ] ) <| by norm_num
  exact Filter.Tendsto.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 0 ] with x hx; rw [ h_eq x hx, mul_div_cancel_left₀ _ ( by positivity ) ] ) ( h_conv.trans ( by rw [ integral_exp_neg_Ioi ] ; norm_num ) )

end FKS
