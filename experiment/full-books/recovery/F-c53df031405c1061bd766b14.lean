import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap04.section03
import ReasLib.Analysis.Calculus.DerivativeTest
import ReasLib.Analysis.Calculus.IteratedDeriv
import ReasLib.Analysis.Calculus.Taylor
import ReasLib.Analysis.Real.Interval
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c53df031405c1061bd766b14



open Set SignType

section Chap04
section Section03

                                                                       
                                                    
                                                         

noncomputable def recovered_0 (f : ℝ → ℝ) (x0 : ℝ) (n : ℕ) :
    Polynomial ℝ :=
  Finset.sum (Finset.range (n + 1)) fun k =>
    Polynomial.C ((iteratedDeriv k f x0) / (Nat.factorial k)) *
      (Polynomial.X - Polynomial.C x0) ^ k

                                                                                                

example : @recovered_0 = (by first | exact @_root_.taylorPolynomial | (apply _root_.taylorPolynomial <;> assumption) | (intros; apply _root_.taylorPolynomial <;> assumption)) := rfl
#print axioms recovered_0
noncomputable abbrev taylorPolynomial (f : ℝ → ℝ) (x0 : ℝ) (n : ℕ) :
    Polynomial ℝ :=
  Finset.sum (Finset.range (n + 1)) fun k =>
    Polynomial.C ((iteratedDeriv k f x0) / (Nat.factorial k)) *
      (Polynomial.X - Polynomial.C x0) ^ k

                                                                                                

lemma recovered_1 {f : ℝ → ℝ} {x0 x c : ℝ} {k n : ℕ}
    (hx0x : x0 < x) (hc : c ∈ Set.Ioo x0 x)
    (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x)) (hk : k ≤ n + 1) :
    iteratedDerivWithin k f (Set.Icc x0 x) c = iteratedDeriv k f c := by
  first
  | exact _root_.iteratedDerivWithin_eq_iteratedDeriv_Icc
  | exact _root_.iteratedDerivWithin_eq_iteratedDeriv_Icc (f := f) (x0 := x0) (x := x) (c := c) (k := k) (n := n) (hx0x := hx0x) (hc := hc) (hcont := hcont) (hk := hk)
  | solve | apply _root_.iteratedDerivWithin_eq_iteratedDeriv_Icc <;> assumption
  | solve | symm; apply _root_.iteratedDerivWithin_eq_iteratedDeriv_Icc <;> assumption

#print axioms recovered_1
alias «iteratedDerivWithin_eq_iteratedDeriv_Icc» := recovered_1

lemma recovered_2 {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x0 < x) (hcontAt : ContDiffAt ℝ (n + 1) f x0) :
    taylorWithinEval f n (Set.Icc x0 x) x0 x =
      (taylorPolynomial f x0 n).eval x := by
  first
  | exact _root_.taylorWithinEval_eq_taylorPolynomial
  | exact _root_.taylorWithinEval_eq_taylorPolynomial (f := f) (x0 := x0) (x := x) (n := n) (hx0x := hx0x) (hcontAt := hcontAt)
  | solve | apply _root_.taylorWithinEval_eq_taylorPolynomial <;> assumption
  | solve | symm; apply _root_.taylorWithinEval_eq_taylorPolynomial <;> assumption

#print axioms recovered_2
alias «taylorWithinEval_eq_taylorPolynomial» := recovered_2

lemma recovered_3 {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x0 < x) (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x))
    (hcontAt : ContDiffAt ℝ (n + 1) f x0) :
    ∃ c ∈ Set.Icc x0 x,
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1) := by
  first
  | exact _root_.taylor_with_remainder_pos
  | exact _root_.taylor_with_remainder_pos (f := f) (x0 := x0) (x := x) (n := n) (hx0x := hx0x) (hcont := hcont) (hcontAt := hcontAt)
  | solve | apply _root_.taylor_with_remainder_pos <;> assumption
  | solve | symm; apply _root_.taylor_with_remainder_pos <;> assumption

#print axioms recovered_3
alias «taylor_with_remainder_pos» := recovered_3

lemma recovered_4 {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x < x0) (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x x0))
    (hcontAt : ContDiffAt ℝ (n + 1) f x0) :
    ∃ c ∈ Set.Icc x x0,
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1) := by
  first
  | exact _root_.taylor_with_remainder_neg
  | exact _root_.taylor_with_remainder_neg (f := f) (x0 := x0) (x := x) (n := n) (hx0x := hx0x) (hcont := hcont) (hcontAt := hcontAt)
  | solve | apply _root_.taylor_with_remainder_neg <;> assumption
  | solve | symm; apply _root_.taylor_with_remainder_neg <;> assumption

#print axioms recovered_4
alias «taylor_with_remainder_neg» := recovered_4

theorem recovered_5 {f : ℝ → ℝ} {a b x0 x : ℝ} {n : ℕ}
    (hx0 : x0 ∈ Set.Ioo a b) (hx : x ∈ Set.Icc a b) (hx0x : x0 ≠ x)
    (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc (min x0 x) (max x0 x),
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1) := by
  first
  | exact _root_.taylor_with_remainder
  | exact _root_.taylor_with_remainder (f := f) (a := a) (b := b) (x0 := x0) (x := x) (n := n) (hx0 := hx0) (hx := hx) (hx0x := hx0x) (hcont := hcont)
  | solve | apply _root_.taylor_with_remainder <;> assumption
  | solve | symm; apply _root_.taylor_with_remainder <;> assumption

#print axioms recovered_5
alias «taylor_with_remainder» := recovered_5

lemma recovered_6 {x x0 y : ℝ}
    (hy : y ∈ Set.Icc (min x x0) (max x x0)) : |y - x0| ≤ |x - x0| := by
  classical
  by_cases hx : x ≤ x0
  · have hmin : min x x0 = x := min_eq_left hx
    have hmax : max x x0 = x0 := max_eq_right hx
    have hy' : x ≤ y ∧ y ≤ x0 := by simpa [hmin, hmax] using hy
    have hy_le : y ≤ x0 := hy'.2
    have hy_ge : x ≤ y := hy'.1
    have hy_nonneg : 0 ≤ x0 - y := sub_nonneg.mpr hy_le
    have hx_nonneg : 0 ≤ x0 - x := sub_nonneg.mpr hx
    have hcmp : x0 - y ≤ x0 - x := by
      linarith
    have hy_abs : |y - x0| = x0 - y := by
      have : |x0 - y| = x0 - y := abs_of_nonneg hy_nonneg
      simpa [abs_sub_comm] using this
    have hx_abs : |x - x0| = x0 - x := by
      have : |x0 - x| = x0 - x := abs_of_nonneg hx_nonneg
      simpa [abs_sub_comm] using this
    simpa [hy_abs, hx_abs] using hcmp
  · have hx' : x0 ≤ x := le_of_lt (not_le.mp hx)
    have hmin : min x x0 = x0 := min_eq_right hx'
    have hmax : max x x0 = x := max_eq_left hx'
    have hy' : x0 ≤ y ∧ y ≤ x := by simpa [hmin, hmax] using hy
    have hy_le : y ≤ x := hy'.2
    have hy_ge : x0 ≤ y := hy'.1
    have hy_nonneg : 0 ≤ y - x0 := sub_nonneg.mpr hy_ge
    have hx_nonneg : 0 ≤ x - x0 := sub_nonneg.mpr hx'
    have hcmp : y - x0 ≤ x - x0 := by
      linarith
    have hy_abs : |y - x0| = y - x0 := by
      simp [abs_of_nonneg hy_nonneg]
    have hx_abs : |x - x0| = x - x0 := by
      simp [abs_of_nonneg hx_nonneg]
    simpa [hy_abs, hx_abs] using hcmp

#print axioms recovered_6
alias «abs_sub_le_of_mem_interval» := recovered_6

lemma recovered_7 {a b x0 x : ℝ}
    (hx0 : x0 ∈ Set.Ioo a b)
    (hx : |x - x0| < min (x0 - a) (b - x0)) :
    Set.Icc (min x x0) (max x x0) ⊆ Set.Ioo a b := by
  first
  | exact _root_.interval_subset_Ioo_of_abs_sub_lt
  | exact _root_.interval_subset_Ioo_of_abs_sub_lt (a := a) (b := b) (x0 := x0) (x := x) (hx0 := hx0) (hx := hx)
  | solve | apply _root_.interval_subset_Ioo_of_abs_sub_lt <;> assumption
  | solve | symm; apply _root_.interval_subset_Ioo_of_abs_sub_lt <;> assumption

#print axioms recovered_7
alias «interval_subset_Ioo_of_abs_sub_lt» := recovered_7

theorem recovered_8 {f : ℝ → ℝ} {a b x0 : ℝ}
    (hx0 : x0 ∈ Set.Ioo a b) (hcont : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hderiv_zero : deriv f x0 = 0) (hpos : deriv (deriv f) x0 > 0) :
    ∃ ε > 0, ∀ {x}, x ∈ Set.Ioo a b → x ≠ x0 → |x - x0| < ε → f x0 < f x := by
  first
  | exact _root_.second_derivative_test
  | exact _root_.second_derivative_test (f := f) (a := a) (b := b) (x0 := x0) (hx0 := hx0) (hcont := hcont) (hderiv_zero := hderiv_zero) (hpos := hpos)
  | solve | apply _root_.second_derivative_test <;> assumption
  | solve | symm; apply _root_.second_derivative_test <;> assumption

#print axioms recovered_8
alias «second_derivative_test» := recovered_8
end Section03
end Chap04



end Recovery_F_c53df031405c1061bd766b14
