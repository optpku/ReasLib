import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section04_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_697de4bbba179b777909acac




section Chap05
section Section04

/-  Helper for Theorem 5.4.1: extract a Fourier-span element that approximates a target
continuous function within a prescribed sup-norm error. -/

lemma recovered_0
    (f : C(AddCircle (1 : ℝ), ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : C(AddCircle (1 : ℝ), ℂ),
      P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ∧ ‖f - P‖ < ε := by
  first
  | exact _root_.helperForTheorem_5_4_1_dense_span_witness
  | solve | apply _root_.helperForTheorem_5_4_1_dense_span_witness <;> assumption

#print axioms recovered_0

lemma recovered_1
    {P : C(AddCircle (1 : ℝ), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    ∃ c : ℤ →₀ ℂ, P = c.sum (fun n a => a • fourierCharacter n) := by
  first
  | exact _root_.helperForTheorem_5_4_1_span_element_has_finsupp_expansion
  | solve | apply _root_.helperForTheorem_5_4_1_span_element_has_finsupp_expansion <;> assumption

#print axioms recovered_1

lemma recovered_2
    (c : ℤ →₀ ℂ) :
    let N : ℕ := c.support.sup Int.natAbs
    ∀ n ∈ c.support, n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  first
  | exact _root_.helperForTheorem_5_4_1_support_in_symmetric_Icc
  | solve | apply _root_.helperForTheorem_5_4_1_support_in_symmetric_Icc <;> assumption

#print axioms recovered_2

lemma recovered_3
    (c : ℤ →₀ ℂ) :
    IsTrigonometricPolynomial (c.sum (fun n a => a • fourierCharacter n)) := by
  first
  | exact _root_.helperForTheorem_5_4_1_isTrig_of_finsupp_expansion
  | solve | apply _root_.helperForTheorem_5_4_1_isTrig_of_finsupp_expansion <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : C(AddCircle (1 : ℝ), ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : C(AddCircle (1 : ℝ), ℂ),
      IsTrigonometricPolynomial P ∧ ‖f - P‖ ≤ ε := by
  first
  | exact _root_.exists_trigonometricPolynomial_uniform_approximation
  | solve | apply _root_.exists_trigonometricPolynomial_uniform_approximation <;> assumption

#print axioms recovered_4

lemma recovered_5
    (f g : C(AddCircle (1 : ℝ), ℂ)) :
    Continuous (fun x : AddCircle (1 : ℝ) =>
      ∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))) := by
  first
  | exact _root_.periodicConvolution_continuous
  | solve | apply _root_.periodicConvolution_continuous <;> assumption

#print axioms recovered_5

noncomputable def recovered_6 (f g : C(AddCircle (1 : ℝ), ℂ)) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨(fun x : AddCircle (1 : ℝ) =>
      ∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))),
    periodicConvolution_continuous f g⟩

/-  Lemma 5.4.4a (Basic properties of periodic convolution (a), Closure):
if `f, g ∈ C(ℝ/ℤ; ℂ)`, then `f * g ∈ C(ℝ/ℤ; ℂ)`.
In this file, `f * g` is represented by `periodicConvolution f g`. -/

example : @recovered_6 = @_root_.periodicConvolution := rfl
#print axioms recovered_6

lemma recovered_7
    (f g : C(AddCircle (1 : ℝ), ℂ)) :
    Continuous (periodicConvolution f g) := by
  first
  | exact _root_.periodicConvolution_continuous_closure
  | solve | apply _root_.periodicConvolution_continuous_closure <;> assumption

#print axioms recovered_7

lemma recovered_8
    (f g : C(AddCircle (1 : ℝ), ℂ)) (x : AddCircle (1 : ℝ)) :
    (∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ)) * g (x - (y : AddCircle (1 : ℝ)))) =
      MeasureTheory.convolution (fun t : AddCircle (1 : ℝ) => f t)
        (fun t : AddCircle (1 : ℝ) => g t)
        (ContinuousLinearMap.mul ℂ ℂ)
        (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) x := by
  first
  | exact _root_.helperForLemma_5_4_4b_eval_eq_addcircle_convolution
  | solve | apply _root_.helperForLemma_5_4_4b_eval_eq_addcircle_convolution <;> assumption

#print axioms recovered_8

lemma recovered_9
    (F G : AddCircle (1 : ℝ) → ℂ) :
    MeasureTheory.convolution G F (ContinuousLinearMap.mul ℂ ℂ)
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
    MeasureTheory.convolution G F (ContinuousLinearMap.mul ℂ ℂ).flip
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
  first
  | exact _root_.helperForLemma_5_4_4b_mul_convolution_eq_flip_convolution
  | solve | apply _root_.helperForLemma_5_4_4b_mul_convolution_eq_flip_convolution <;> assumption

#print axioms recovered_9

lemma recovered_10
    (F G : AddCircle (1 : ℝ) → ℂ) :
    MeasureTheory.convolution F G (ContinuousLinearMap.mul ℂ ℂ)
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) =
    MeasureTheory.convolution G F (ContinuousLinearMap.mul ℂ ℂ)
      (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (1 : ℝ))) := by
  first
  | exact _root_.helperForLemma_5_4_4b_addcircle_convolution_comm
  | solve | apply _root_.helperForLemma_5_4_4b_addcircle_convolution_comm <;> assumption

#print axioms recovered_10

lemma recovered_11
    (f g : C(AddCircle (1 : ℝ), ℂ)) :
    periodicConvolution f g = periodicConvolution g f := by
  first
  | exact _root_.periodicConvolution_comm
  | solve | apply _root_.periodicConvolution_comm <;> assumption

#print axioms recovered_11

lemma recovered_12
    (f g h : C(AddCircle (1 : ℝ), ℂ)) (c : ℂ) :
    periodicConvolution f (g + h) = periodicConvolution f g + periodicConvolution f h ∧
    periodicConvolution (f + g) h = periodicConvolution f h + periodicConvolution g h ∧
    c • periodicConvolution f g = periodicConvolution (c • f) g ∧
    periodicConvolution (c • f) g = periodicConvolution f (c • g) := by
  first
  | exact _root_.periodicConvolution_bilinearity
  | solve | apply _root_.periodicConvolution_bilinearity <;> assumption

#print axioms recovered_12

lemma recovered_13
    (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourierCharacter n (x - y) = fourierCharacter n x * fourierCharacter (-n) y := by
  first
  | exact _root_.helperForLemma_5_4_5_character_sub_factorization
  | solve | apply _root_.helperForLemma_5_4_5_character_sub_factorization <;> assumption

#print axioms recovered_13

lemma recovered_14
    (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    (∫ y in Set.Icc (0 : ℝ) 1,
      f (y : AddCircle (1 : ℝ)) * fourierCharacter (-n) (y : AddCircle (1 : ℝ)))
      = fourierTransform f n := by
  first
  | exact _root_.helperForLemma_5_4_5_intervalIntegral_eq_fourierTransform
  | solve | apply _root_.helperForLemma_5_4_5_intervalIntegral_eq_fourierTransform <;> assumption

#print axioms recovered_14

lemma recovered_15
    (f g : C(AddCircle (1 : ℝ), ℂ)) (c : ℂ) :
    periodicConvolution f (c • g) = c • periodicConvolution f g := by
  first
  | exact _root_.helperForLemma_5_4_5_convolution_right_smul
  | solve | apply _root_.helperForLemma_5_4_5_convolution_right_smul <;> assumption

#print axioms recovered_15

lemma recovered_16
    (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    periodicConvolution f (fourierCharacter n) = (fourierTransform f n) • fourierCharacter n := by
  first
  | exact _root_.helperForLemma_5_4_5_convolution_with_character
  | solve | apply _root_.helperForLemma_5_4_5_convolution_with_character <;> assumption

#print axioms recovered_16

lemma recovered_17
    (f : C(AddCircle (1 : ℝ), ℂ)) (N : ℕ) (c : ℤ → ℂ) :
    periodicConvolution f
      (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k => c k • fourierCharacter k))
      =
    Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k => (fourierTransform f k * c k) • fourierCharacter k) := by
  first
  | exact _root_.helperForLemma_5_4_5_convolution_finite_fourier_sum
  | solve | apply _root_.helperForLemma_5_4_5_convolution_finite_fourier_sum <;> assumption

#print axioms recovered_17

lemma recovered_18
    (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) (N : ℕ) (c : ℤ → ℂ) :
    periodicConvolution f (fourierCharacter n) = (fourierTransform f n) • fourierCharacter n ∧
    periodicConvolution f
      (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k => c k • fourierCharacter k))
      =
    Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k => (fourierTransform f k * c k) • fourierCharacter k) ∧
    IsTrigonometricPolynomial
      (periodicConvolution f
        (Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k => c k • fourierCharacter k))) := by
  first
  | exact _root_.periodicConvolution_fourierCharacter_and_trigSum
  | solve | apply _root_.periodicConvolution_fourierCharacter_and_trigSum <;> assumption

#print axioms recovered_18

def recovered_19
    (ε δ : ℝ) (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  0 < ε ∧
  0 < δ ∧
  δ < (1 / 2 : ℝ) ∧
  (∀ x : AddCircle (1 : ℝ), (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
  (∫ y in Set.Icc (0 : ℝ) 1, f (y : AddCircle (1 : ℝ))) = (1 : ℂ) ∧
  ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 - δ → ‖f (x : AddCircle (1 : ℝ))‖ < ε



example : @recovered_19 = @_root_.IsPeriodicApproximationToIdentity := rfl
#print axioms recovered_19
end Section04
end Chap05



end Recovery_F_697de4bbba179b777909acac
