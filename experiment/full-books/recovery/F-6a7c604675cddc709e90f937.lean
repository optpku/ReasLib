import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section03
import ReasLib.Analysis.SpecialFunctions.LogIntegrability
import ReasLib.MeasureTheory.Integral.ChangeOfVariables
import ReasLib.MeasureTheory.Integral.FundamentalTheorem
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6a7c604675cddc709e90f937



open MeasureTheory
open scoped Topology

section Chap05
section Section03

                                                                          
                                                                           
                                                                         

theorem recovered_0 {a b : ℝ} {F f : ℝ → ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x)
    (hinteg : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = F b - F a := by
  first
  | exact _root_.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
  | exact _root_.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := a) (b := b) (F := F) (f := f) (hab := hab) (hcont := hcont) (hderiv := hderiv) (hinteg := hinteg)
  | solve | apply _root_.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le <;> assumption
  | solve | symm; apply _root_.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le <;> assumption

#print axioms recovered_0
alias «intervalIntegral_deriv_eq_sub» := recovered_0

lemma recovered_1 :
    ∫ x in (0 : ℝ)..1, x^2 = (1 : ℝ) / 3 := by
  first
  | exact _root_.integral_square_unit_interval
  | solve | apply _root_.integral_square_unit_interval <;> assumption
  | solve | symm; apply _root_.integral_square_unit_interval <;> assumption

#print axioms recovered_1
alias «integral_square_unit_interval» := recovered_1

theorem recovered_2
    {a b : ℝ} {f : ℝ → ℝ}
    (hinteg : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) ∧
      ∀ {c}, c ∈ Set.Ioo a b → ContinuousAt f c →
        HasDerivAt (fun x => ∫ t in a..x, f t) (f c) c := by
  first
  | exact _root_.intervalIntegral.continuousOn_primitive_and_hasDerivAt
  | exact _root_.intervalIntegral.continuousOn_primitive_and_hasDerivAt (a := a) (b := b) (f := f) (hinteg := hinteg)
  | solve | apply _root_.intervalIntegral.continuousOn_primitive_and_hasDerivAt <;> assumption
  | solve | symm; apply _root_.intervalIntegral.continuousOn_primitive_and_hasDerivAt <;> assumption

#print axioms recovered_2
alias «fundamental_theorem_of_calculus_second» := recovered_2

theorem recovered_3
    {a b c d : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b)
    (hg_diff : ContDiffOn ℝ 1 g (Set.Icc a b))
    (hf_cont : ContinuousOn f (Set.Icc c d))
    (hg_maps : Set.MapsTo g (Set.Icc a b) (Set.Icc c d)) :
    ∫ x in a..b, f (g x) * deriv g x = ∫ s in g a..g b, f s := by
  first
  | exact _root_.intervalIntegral.integral_comp_mul_deriv_of_contDiffOn_Icc
  | exact _root_.intervalIntegral.integral_comp_mul_deriv_of_contDiffOn_Icc (a := a) (b := b) (c := c) (d := d) (f := f) (g := g) (hab := hab) (hg_diff := hg_diff) (hf_cont := hf_cont) (hg_maps := hg_maps)
  | solve | apply _root_.intervalIntegral.integral_comp_mul_deriv_of_contDiffOn_Icc <;> assumption
  | solve | symm; apply _root_.intervalIntegral.integral_comp_mul_deriv_of_contDiffOn_Icc <;> assumption

#print axioms recovered_3
alias «intervalIntegral_change_of_variables» := recovered_3

lemma recovered_4 :
    ∫ x in (0 : ℝ)..Real.sqrt Real.pi, x * Real.cos (x^2) = 0 := by
  first
  | exact _root_.integral_mul_cos_square_root_pi
  | solve | apply _root_.integral_mul_cos_square_root_pi <;> assumption
  | solve | symm; apply _root_.integral_mul_cos_square_root_pi <;> assumption

#print axioms recovered_4
alias «integral_mul_cos_square_root_pi» := recovered_4

lemma recovered_5 :
    ¬ MeasureTheory.IntegrableOn (fun x : ℝ => Real.log (|x|) / x) (Set.Icc (-1 : ℝ) 1) := by
  exact _root_.MeasureTheory.not_integrableOn_log_abs_div_id_Icc (a := -1) (b := 1) (by norm_num) (by constructor <;> norm_num)
#print axioms recovered_5
alias «not_integrable_log_abs_div_x_on_neg_one_one» := recovered_5
end Section03
end Chap05



end Recovery_F_6a7c604675cddc709e90f937
