import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section03
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4259f7e28f043752c095a776




section Chap05
section Section03

/-  The exponential mode `x ↦ exp(2π i n x)` is continuous and `1`-periodic on `ℝ`. -/

lemma recovered_0 (n : ℤ) :
    Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) ∧
      Function.Periodic (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) 1 := by
  first
  | exact _root_.fourierCharacter_formula_continuous_periodic
  | solve | apply _root_.fourierCharacter_formula_continuous_periodic <;> assumption

#print axioms recovered_0

noncomputable def recovered_1 (n : ℤ) :
    C(AddCircle (1 : ℝ), ℂ) :=
  fourier (T := (1 : ℝ)) n

/-  Evaluation formula for the character `e_n`. -/

example : @recovered_1 = @_root_.fourierCharacter := rfl
#print axioms recovered_1

lemma recovered_2 (n : ℤ) (x : ℝ) :
    fourierCharacter n (x : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  first
  | exact _root_.fourierCharacter_apply
  | solve | apply _root_.fourierCharacter_apply <;> assumption

#print axioms recovered_2

lemma recovered_3 (n m : ℤ) :
    (inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) (fourierLp (T := (1 : ℝ)) (p := 2) m) =
      (if n = m then (1 : ℂ) else 0)) ∧
    ‖fourierLp (T := (1 : ℝ)) (p := 2) n‖ = (1 : ℝ) := by
  first
  | exact _root_.fourierCharacter_orthonormal_system
  | solve | apply _root_.fourierCharacter_orthonormal_system <;> assumption

#print axioms recovered_3

def recovered_4 (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  ∃ N : ℕ, ∃ c : ℤ → ℂ,
    f = Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => c n • fourierCharacter n)

/-  Helper for Corollary 5.3.6: coefficient extraction on a finite support set. -/

example : @recovered_4 = @_root_.IsTrigonometricPolynomial := rfl
#print axioms recovered_4

lemma recovered_5
    (s : Finset ℤ) (c : ℤ → ℂ) {n : ℤ} (hn : n ∈ s) :
    inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
      (Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k)) = c n := by
  first
  | exact _root_.helperForCorollary_5_3_6_inner_on_support
  | solve | apply _root_.helperForCorollary_5_3_6_inner_on_support <;> assumption

#print axioms recovered_5

lemma recovered_6
    (s : Finset ℤ) (c : ℤ → ℂ) {n : ℤ} (hn : n ∉ s) :
    inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
      (Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k)) = 0 := by
  first
  | exact _root_.helperForCorollary_5_3_6_inner_off_support
  | solve | apply _root_.helperForCorollary_5_3_6_inner_off_support <;> assumption

#print axioms recovered_6

lemma recovered_7
    (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖Finset.sum s (fun k => c k • fourierLp (T := (1 : ℝ)) (p := 2) k)‖ ^ (2 : ℕ) =
      Finset.sum s (fun k => ‖c k‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.helperForCorollary_5_3_6_normSq_finite_sum
  | solve | apply _root_.helperForCorollary_5_3_6_normSq_finite_sum <;> assumption

#print axioms recovered_7

theorem recovered_8 (N : ℕ) (c : ℤ → ℂ) :
    let f :=
      Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun n => c n • fourierLp (T := (1 : ℝ)) (p := 2) n)
    (∀ n : ℤ,
      n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) →
        inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) f = c n) ∧
    (∀ n : ℤ,
      n ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) →
        inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n) f = 0) ∧
    ‖f‖ ^ (2 : ℕ) =
      Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => ‖c n‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.trigonometricPolynomial_fourierCoefficients_and_normSq
  | solve | apply _root_.trigonometricPolynomial_fourierCoefficients_and_normSq <;> assumption

#print axioms recovered_8

noncomputable def recovered_9 (f : C(AddCircle (1 : ℝ), ℂ)) : ℤ → ℂ :=
  fourierCoeff f

/-  For `f ∈ C(ℝ/ℤ; ℂ)`, the Fourier series term family is
`n ↦ \hat f(n) e_n`. -/

example : @recovered_9 = @_root_.fourierTransform := rfl
#print axioms recovered_9

noncomputable def recovered_10 (f : C(AddCircle (1 : ℝ), ℂ)) :
    ℤ → C(AddCircle (1 : ℝ), ℂ) :=
  fun n => (fourierTransform f n) • fourierCharacter n

/-  Definition 5.3.8 (Fourier inversion, Fourier series, and Plancherel formula):
for `f ∈ C(ℝ/ℤ; ℂ)`, the Fourier series is the formal family `n ↦ \hat f(n) e_n`; if `f`
is a trigonometric polynomial, then `f` equals a finite sum of these Fourier-series terms;
and in the same finite case one has the Parseval/Plancherel identity. -/

example : @recovered_10 = @_root_.fourierSeriesOnAddCircle := rfl
#print axioms recovered_10

def recovered_11
    (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
    (fourierSeriesOnAddCircle f =
      fun n : ℤ => (fourierTransform f n) • fourierCharacter n) ∧
    (IsTrigonometricPolynomial f →
      ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
        f = Finset.sum s (fun n => fourierSeriesOnAddCircle f n)) ∧
    (IsTrigonometricPolynomial f →
      ∃ s : Finset ℤ,
        (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
        (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
          ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
          Finset.sum s (fun n => ‖fourierTransform f n‖ ^ (2 : ℕ)))

/-  Bridge `fourierTransform` to the `L²` inner product with Fourier modes. -/

example : @recovered_11 = @_root_.fourierSeries_inversion_plancherel_onAddCircle := rfl
#print axioms recovered_11

lemma recovered_12
    (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    fourierTransform f n =
      inner ℂ (fourierLp (T := (1 : ℝ)) (p := 2) n)
        (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) := by
  first
  | exact _root_.fourierTransform_eq_inner_fourierLp_toLp
  | solve | apply _root_.fourierTransform_eq_inner_fourierLp_toLp <;> assumption

#print axioms recovered_12

theorem recovered_13
    (f : C(AddCircle (1 : ℝ), ℂ)) (hf : IsTrigonometricPolynomial f) :
    ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
      f = Finset.sum s (fun n => fourierSeriesOnAddCircle f n) := by
  first
  | exact _root_.trigonometricPolynomial_fourierInversion
  | solve | apply _root_.trigonometricPolynomial_fourierInversion <;> assumption

#print axioms recovered_13

theorem recovered_14
    (f : C(AddCircle (1 : ℝ), ℂ)) (hf : IsTrigonometricPolynomial f) :
    ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∉ s → fourierTransform f n = 0) ∧
      (∫ x : AddCircle (1 : ℝ), ‖f x‖ ^ (2 : ℕ)
        ∂(AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (1 : ℝ)))) =
        Finset.sum s (fun n => ‖fourierTransform f n‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.trigonometricPolynomial_plancherel_formula
  | solve | apply _root_.trigonometricPolynomial_plancherel_formula <;> assumption

#print axioms recovered_14
end Section03
end Chap05



end Recovery_F_4259f7e28f043752c095a776
