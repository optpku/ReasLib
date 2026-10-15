import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap04.section03
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c53df031405c1061bd766b14



open Set SignType

section Chap04
section Section03

/-  Definition 4.3.1: For an `n`-times differentiable function `f` near
`x0 ∈ ℝ`, the nth-order Taylor polynomial at `x0` is
`P_n^{x0}(x) = ∑_{k=0}^n f^(k)(x0) / k! * (x - x0)^k`. -/

noncomputable def recovered_0 (f : ℝ → ℝ) (x0 : ℝ) (n : ℕ) :
    Polynomial ℝ :=
  Finset.sum (Finset.range (n + 1)) fun k =>
    Polynomial.C ((iteratedDeriv k f x0) / (Nat.factorial k)) *
      (Polynomial.X - Polynomial.C x0) ^ k

/-  On an interior point of `Icc x₀ x`, within-iterated derivatives agree with ordinary ones. -/

example : @recovered_0 = @_root_.taylorPolynomial := rfl
#print axioms recovered_0

lemma recovered_1 {f : ℝ → ℝ} {x0 x c : ℝ} {k n : ℕ}
    (hx0x : x0 < x) (hc : c ∈ Set.Ioo x0 x)
    (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x)) (hk : k ≤ n + 1) :
    iteratedDerivWithin k f (Set.Icc x0 x) c = iteratedDeriv k f c := by
  first
  | exact _root_.iteratedDerivWithin_eq_iteratedDeriv_Icc
  | solve | apply _root_.iteratedDerivWithin_eq_iteratedDeriv_Icc <;> assumption

#print axioms recovered_1

lemma recovered_2 {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x0 < x) (hcontAt : ContDiffAt ℝ (n + 1) f x0) :
    taylorWithinEval f n (Set.Icc x0 x) x0 x =
      (taylorPolynomial f x0 n).eval x := by
  first
  | exact _root_.taylorWithinEval_eq_taylorPolynomial
  | solve | apply _root_.taylorWithinEval_eq_taylorPolynomial <;> assumption

#print axioms recovered_2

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
  | solve | apply _root_.taylor_with_remainder_pos <;> assumption

#print axioms recovered_3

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
  | solve | apply _root_.taylor_with_remainder_neg <;> assumption

#print axioms recovered_4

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
  | solve | apply _root_.taylor_with_remainder <;> assumption

#print axioms recovered_5

lemma recovered_6 {x x0 y : ℝ}
    (hy : y ∈ Set.Icc (min x x0) (max x x0)) : |y - x0| ≤ |x - x0| := by
  first
  | exact _root_.abs_sub_le_of_mem_interval
  | solve | apply _root_.abs_sub_le_of_mem_interval <;> assumption

#print axioms recovered_6

lemma recovered_7 {a b x0 x : ℝ}
    (hx0 : x0 ∈ Set.Ioo a b)
    (hx : |x - x0| < min (x0 - a) (b - x0)) :
    Set.Icc (min x x0) (max x x0) ⊆ Set.Ioo a b := by
  first
  | exact _root_.interval_subset_Ioo_of_abs_sub_lt
  | solve | apply _root_.interval_subset_Ioo_of_abs_sub_lt <;> assumption

#print axioms recovered_7

theorem recovered_8 {f : ℝ → ℝ} {a b x0 : ℝ}
    (hx0 : x0 ∈ Set.Ioo a b) (hcont : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hderiv_zero : deriv f x0 = 0) (hpos : deriv (deriv f) x0 > 0) :
    ∃ ε > 0, ∀ {x}, x ∈ Set.Ioo a b → x ≠ x0 → |x - x0| < ε → f x0 < f x := by
  first
  | exact _root_.second_derivative_test
  | solve | apply _root_.second_derivative_test <;> assumption

#print axioms recovered_8
end Section03
end Chap04



end Recovery_F_c53df031405c1061bd766b14
