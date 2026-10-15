import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section03
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6a7c604675cddc709e90f937



open MeasureTheory
open scoped Topology

section Chap05
section Section03

/-  Theorem 5.3.1 (Fundamental theorem of calculus, first form). If `F` is
continuous on `[a, b]`, differentiable on `(a, b)` with derivative `f`, and
`f` is Riemann integrable on `[a, b]`, then `∫_{a}^{b} f = F b - F a`. -/

theorem recovered_0 {a b : ℝ} {F f : ℝ → ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x)
    (hinteg : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = F b - F a := by
  first
  | exact _root_.intervalIntegral_deriv_eq_sub
  | solve | apply _root_.intervalIntegral_deriv_eq_sub <;> assumption

#print axioms recovered_0

lemma recovered_1 :
    ∫ x in (0 : ℝ)..1, x^2 = (1 : ℝ) / 3 := by
  first
  | exact _root_.integral_square_unit_interval
  | solve | apply _root_.integral_square_unit_interval <;> assumption

#print axioms recovered_1

theorem recovered_2
    {a b : ℝ} {f : ℝ → ℝ}
    (hinteg : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) ∧
      ∀ {c}, c ∈ Set.Ioo a b → ContinuousAt f c →
        HasDerivAt (fun x => ∫ t in a..x, f t) (f c) c := by
  first
  | exact _root_.fundamental_theorem_of_calculus_second
  | solve | apply _root_.fundamental_theorem_of_calculus_second <;> assumption

#print axioms recovered_2

theorem recovered_3
    {a b c d : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b)
    (hg_diff : ContDiffOn ℝ 1 g (Set.Icc a b))
    (hf_cont : ContinuousOn f (Set.Icc c d))
    (hg_maps : Set.MapsTo g (Set.Icc a b) (Set.Icc c d)) :
    ∫ x in a..b, f (g x) * deriv g x = ∫ s in g a..g b, f s := by
  first
  | exact _root_.intervalIntegral_change_of_variables
  | solve | apply _root_.intervalIntegral_change_of_variables <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    ∫ x in (0 : ℝ)..Real.sqrt Real.pi, x * Real.cos (x^2) = 0 := by
  first
  | exact _root_.integral_mul_cos_square_root_pi
  | solve | apply _root_.integral_mul_cos_square_root_pi <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    ¬ MeasureTheory.IntegrableOn (fun x : ℝ => Real.log (|x|) / x) (Set.Icc (-1 : ℝ) 1) := by
  first
  | exact _root_.not_integrable_log_abs_div_x_on_neg_one_one
  | solve | apply _root_.not_integrable_log_abs_div_x_on_neg_one_one <;> assumption

#print axioms recovered_5
end Section03
end Chap05



end Recovery_F_6a7c604675cddc709e90f937
