import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section06
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_07cd047a3002e7a9495f3161



section Chap04
section Section06

/-  Definition 4.6.1 (Complex numbers): the set of complex numbers is
`{a + b i | a, b ∈ ℝ}`, where `i` is a symbol satisfying `i^2 = -1`.
In Lean, this is identified with the existing type `ℂ`. -/

abbrev recovered_0 : Type := ℂ

/-  Every complex number can be written in the form `a + b i` with `a b : ℝ`. -/

example : @recovered_0 = @_root_.complexNumbers := rfl
#print axioms recovered_0

theorem recovered_1 (z : ℂ) :
    ∃ a b : ℝ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  exact ⟨z.re, z.im, (Complex.re_add_im z).symm⟩

#print axioms recovered_1

lemma recovered_2 (z : ℂ) :
    ∃ p : ℝ × ℝ, z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  first
  | exact _root_.helperForLemma_4_6_2_canonicalDecompositionExists
  | solve | apply _root_.helperForLemma_4_6_2_canonicalDecompositionExists <;> assumption

#print axioms recovered_2

lemma recovered_3 {z : ℂ} {p : ℝ × ℝ}
    (h : z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :
    p.1 = z.re ∧ p.2 = z.im := by
  first
  | exact _root_.helperForLemma_4_6_2_coordinatesFromRepresentation
  | solve | apply _root_.helperForLemma_4_6_2_coordinatesFromRepresentation <;> assumption

#print axioms recovered_3

lemma recovered_4 (z : ℂ) (p : ℝ × ℝ)
    (h : z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :
    p = (z.re, z.im) := by
  first
  | exact _root_.helperForLemma_4_6_2_uniqueDecompositionPair
  | solve | apply _root_.helperForLemma_4_6_2_uniqueDecompositionPair <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    Complex.I ^ 2 = (-1 : ℂ) := by
  first
  | exact _root_.helperForLemma_4_6_2_iSquared
  | solve | apply _root_.helperForLemma_4_6_2_iSquared <;> assumption

#print axioms recovered_5

lemma recovered_6 (z : ℂ) :
    -z = ((-1 : ℂ) * z) := by
  first
  | exact _root_.helperForLemma_4_6_2_negEqualsNegOneMul
  | solve | apply _root_.helperForLemma_4_6_2_negEqualsNegOneMul <;> assumption

#print axioms recovered_6

theorem recovered_7 :
    (∀ z : ℂ, ∃! p : ℝ × ℝ, z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∧
    Complex.I ^ 2 = (-1 : ℂ) ∧
    (∀ z : ℂ, -z = ((-1 : ℂ) * z)) := by
  first
  | exact _root_.complex_unique_decomposition_i_sq_and_neg_mul
  | solve | apply _root_.complex_unique_decomposition_i_sq_and_neg_mul <;> assumption

#print axioms recovered_7

abbrev recovered_8 : Type := ℝ × ℝ

/-  Componentwise addition on ordered pairs of real numbers. -/

example : @recovered_8 = @_root_.complexNumbersAsPairs := rfl
#print axioms recovered_8

abbrev recovered_9 (z w : complexNumbersAsPairs) : complexNumbersAsPairs :=
  (z.1 + w.1, z.2 + w.2)

/-  Componentwise negation on ordered pairs of real numbers. -/

example : @recovered_9 = @_root_.complexPairAdd := rfl
#print axioms recovered_9

abbrev recovered_10 (z : complexNumbersAsPairs) : complexNumbersAsPairs :=
  (-z.1, -z.2)

/-  The zero ordered pair `(0, 0)` in `ℝ × ℝ`. -/

example : @recovered_10 = @_root_.complexPairNeg := rfl
#print axioms recovered_10

abbrev recovered_11 : complexNumbersAsPairs := (0, 0)

/-  Definition 4.6.3 (Complex addition, negation, and zero): let `ℂ` be the set
of ordered pairs of real numbers. For `z = (a, b)` and `w = (c, d)`, define
`z + w := (a + c, b + d)`, `-z := (-a, -b)`, and `0_C := (0, 0)`. -/

example : @recovered_11 = @_root_.complexPairZero := rfl
#print axioms recovered_11

def recovered_12 :
    (complexNumbersAsPairs → complexNumbersAsPairs → complexNumbersAsPairs) ×
      (complexNumbersAsPairs → complexNumbersAsPairs) × complexNumbersAsPairs :=
  (complexPairAdd, complexPairNeg, complexPairZero)

/-  Lemma 4.6.1 (Addition on `ℂ` satisfies the abelian group axioms): for all
`z₁ z₂ z₃ : ℂ`, (i) `z₁ + z₂ = z₂ + z₁`, (ii) `(z₁ + z₂) + z₃ = z₁ + (z₂ + z₃)`,
(iii) `z₁ + 0 = 0 + z₁ = z₁`, and (iv) `z₁ + (-z₁) = (-z₁) + z₁ = 0`.
In particular, `(ℂ, +)` is an abelian group with identity element `0`. -/

example : @recovered_12 = @_root_.complexPairAddNegZeroData := rfl
#print axioms recovered_12

theorem recovered_13 :
    (∀ z₁ z₂ : ℂ, z₁ + z₂ = z₂ + z₁) ∧
    (∀ z₁ z₂ z₃ : ℂ, (z₁ + z₂) + z₃ = z₁ + (z₂ + z₃)) ∧
    (∀ z₁ : ℂ, z₁ + 0 = z₁ ∧ 0 + z₁ = z₁) ∧
    (∀ z₁ : ℂ, z₁ + (-z₁) = 0 ∧ (-z₁) + z₁ = 0) := by
  first
  | exact _root_.complex_addition_abelian_group_axioms
  | solve | apply _root_.complex_addition_abelian_group_axioms <;> assumption

#print axioms recovered_13

def recovered_14 :
    (complexNumbersAsPairs → complexNumbersAsPairs → complexNumbersAsPairs) ×
      complexNumbersAsPairs :=
  (fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1), (1, 0))

/-  Definition 4.6.5 (Embedding of real numbers into complex numbers): define
`ι : ℝ → ℂ` by identifying `x : ℝ` with `(x, 0)` in `ℂ`. -/

example : @recovered_14 = @_root_.complexPairMulOneData := rfl
#print axioms recovered_14

def recovered_15 : ℝ → ℂ :=
  fun x => (x : ℂ)

/-  The embedding of real numbers into complex numbers preserves equality,
addition, negation, and multiplication. -/

example : @recovered_15 = @_root_.realToComplexEmbedding := rfl
#print axioms recovered_15

theorem recovered_16 :
    (∀ x y : ℝ, x = y ↔ realToComplexEmbedding x = realToComplexEmbedding y) ∧
    (∀ x₁ x₂ : ℝ,
      realToComplexEmbedding (x₁ + x₂) =
        realToComplexEmbedding x₁ + realToComplexEmbedding x₂) ∧
    (∀ x : ℝ, realToComplexEmbedding (-x) = -realToComplexEmbedding x) ∧
    (∀ x₁ x₂ : ℝ,
      realToComplexEmbedding (x₁ * x₂) =
        realToComplexEmbedding x₁ * realToComplexEmbedding x₂) := by
  first
  | exact _root_.realToComplexEmbedding_respects_operations
  | solve | apply _root_.realToComplexEmbedding_respects_operations <;> assumption

#print axioms recovered_16

def recovered_17 : ℂ :=
  ⟨0, 1⟩

/-  A complex number is real when its imaginary part vanishes. -/

example : @recovered_17 = @_root_.imaginaryUnit := rfl
#print axioms recovered_17

def recovered_18 (z : ℂ) : Prop :=
  z.im = 0

/-  A complex number is purely imaginary when its real part vanishes. -/

example : @recovered_18 = @_root_.IsRealComplex := rfl
#print axioms recovered_18

def recovered_19 (z : ℂ) : Prop :=
  z.re = 0

/-  Definition 4.6.7 (Real and imaginary parts; complex conjugate): for `z : ℂ`,
`z = Re(z) + i Im(z)`, a number is real iff `Im(z) = 0`, a number is purely
imaginary iff `Re(z) = 0`, and the complex conjugate is
`conj z = Re(z) - i Im(z)`. -/

example : @recovered_19 = @_root_.IsPurelyImaginaryComplex := rfl
#print axioms recovered_19

theorem recovered_20 (z : ℂ) :
    z = (z.re : ℂ) + Complex.I * (z.im : ℂ) ∧
    (IsRealComplex z ↔ z.im = 0) ∧
    (IsPurelyImaginaryComplex z ↔ z.re = 0) ∧
    star z = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
  first
  | exact _root_.complex_real_imaginary_parts_and_conjugate
  | solve | apply _root_.complex_real_imaginary_parts_and_conjugate <;> assumption

#print axioms recovered_20

lemma recovered_21 (z : ℂ) :
    (z.re : ℂ) = (z + star z) / (2 : ℂ) := by
  first
  | exact _root_.helperForProposition_4_6_2_re_eq_add_star
  | solve | apply _root_.helperForProposition_4_6_2_re_eq_add_star <;> assumption

#print axioms recovered_21

lemma recovered_22 (z : ℂ) :
    (z.im : ℂ) = (z - star z) / ((2 : ℂ) * Complex.I) := by
  first
  | exact _root_.helperForProposition_4_6_2_im_eq_sub_star
  | solve | apply _root_.helperForProposition_4_6_2_im_eq_sub_star <;> assumption

#print axioms recovered_22

theorem recovered_23 (z : ℂ) :
    ((z.re : ℂ) = (z + star z) / (2 : ℂ)) ∧
    ((z.im : ℂ) = (z - star z) / ((2 : ℂ) * Complex.I)) := by
  first
  | exact _root_.complex_re_and_im_eq_conjugate_formulas
  | solve | apply _root_.complex_re_and_im_eq_conjugate_formulas <;> assumption

#print axioms recovered_23

lemma recovered_24 (z w : ℂ) :
    star (z + w) = star z + star w ∧
    star (-z) = -star z ∧
    star (z * w) = star z * star w := by
  first
  | exact _root_.helperForLemma_4_6_3_conj_add_neg_mul
  | solve | apply _root_.helperForLemma_4_6_3_conj_add_neg_mul <;> assumption

#print axioms recovered_24

lemma recovered_25 (z : ℂ) :
    star (star z) = z := by
  first
  | exact _root_.helperForLemma_4_6_3_conj_involutive
  | solve | apply _root_.helperForLemma_4_6_3_conj_involutive <;> assumption

#print axioms recovered_25

lemma recovered_26 (z w : ℂ) :
    star z = star w ↔ z = w := by
  first
  | exact _root_.helperForLemma_4_6_3_conj_eq_iff_eq
  | solve | apply _root_.helperForLemma_4_6_3_conj_eq_iff_eq <;> assumption

#print axioms recovered_26

lemma recovered_27 (z : ℂ) :
    star z = z ↔ IsRealComplex z := by
  first
  | exact _root_.helperForLemma_4_6_3_conj_fixed_iff_isReal
  | solve | apply _root_.helperForLemma_4_6_3_conj_fixed_iff_isReal <;> assumption

#print axioms recovered_27

theorem recovered_28 (z w : ℂ) :
    star (z + w) = star z + star w ∧
    star (-z) = -star z ∧
    star (z * w) = star z * star w ∧
    star (star z) = z ∧
    (star z = star w ↔ z = w) ∧
    (star z = z ↔ IsRealComplex z) := by
  first
  | exact _root_.complex_conjugation_involution
  | solve | apply _root_.complex_conjugation_involution <;> assumption

#print axioms recovered_28

noncomputable abbrev recovered_29 (z : ℂ) : ℝ :=
  ‖z‖

/-  Lemma 4.6.4: for every `z ∈ ℂ`, the complex absolute value `|z|` is a
non-negative real number. -/

example : @recovered_29 = @_root_.complexAbsoluteValue := rfl
#print axioms recovered_29

theorem recovered_30 (z : ℂ) :
    0 ≤ complexAbsoluteValue z := by
  first
  | exact _root_.complexAbsoluteValue_nonnegative
  | solve | apply _root_.complexAbsoluteValue_nonnegative <;> assumption

#print axioms recovered_30

theorem recovered_31 (z : ℂ) :
    complexAbsoluteValue z = 0 ↔ z = 0 := by
  first
  | exact _root_.complexAbsoluteValue_eq_zero_iff
  | solve | apply _root_.complexAbsoluteValue_eq_zero_iff <;> assumption

#print axioms recovered_31

lemma recovered_32 (z : ℂ) :
    z * star z = (Complex.normSq z : ℂ) := by
  first
  | exact _root_.helperForLemma_4_6_6_mulConj_eq_normSqCast
  | solve | apply _root_.helperForLemma_4_6_6_mulConj_eq_normSqCast <;> assumption

#print axioms recovered_32

lemma recovered_33 (z : ℂ) :
    (z * star z).re = Complex.normSq z := by
  first
  | exact _root_.helperForLemma_4_6_6_mulConj_re_eq_normSq
  | solve | apply _root_.helperForLemma_4_6_6_mulConj_re_eq_normSq <;> assumption

#print axioms recovered_33

lemma recovered_34 (z : ℂ) :
    (z * star z).re = (complexAbsoluteValue z) ^ 2 := by
  first
  | exact _root_.helperForLemma_4_6_6_mulConj_re_eq_absSq
  | solve | apply _root_.helperForLemma_4_6_6_mulConj_re_eq_absSq <;> assumption

#print axioms recovered_34

lemma recovered_35 (z : ℂ) :
    Real.sqrt ((complexAbsoluteValue z) ^ 2) = complexAbsoluteValue z := by
  first
  | exact _root_.helperForLemma_4_6_6_sqrt_absSq_eq_absValue
  | solve | apply _root_.helperForLemma_4_6_6_sqrt_absSq_eq_absValue <;> assumption

#print axioms recovered_35

theorem recovered_36 (z : ℂ) :
    z * star z = ((complexAbsoluteValue z) ^ 2 : ℂ) ∧
    complexAbsoluteValue z = Real.sqrt ((z * star z).re) := by
  first
  | exact _root_.complex_mul_conj_eq_abs_sq_and_abs_eq_sqrt
  | solve | apply _root_.complex_mul_conj_eq_abs_sq_and_abs_eq_sqrt <;> assumption

#print axioms recovered_36

lemma recovered_37 (z w : ℂ) :
    complexAbsoluteValue (z * w) = complexAbsoluteValue z * complexAbsoluteValue w := by
  first
  | exact _root_.complexAbsoluteValue_mul
  | solve | apply _root_.complexAbsoluteValue_mul <;> assumption

#print axioms recovered_37

lemma recovered_38 (z : ℂ) :
    complexAbsoluteValue (star z) = complexAbsoluteValue z := by
  first
  | exact _root_.complexAbsoluteValue_conj
  | solve | apply _root_.complexAbsoluteValue_conj <;> assumption

#print axioms recovered_38

theorem recovered_39 (z w : ℂ) :
    w ≠ 0 → complexAbsoluteValue (z / w) = complexAbsoluteValue z / complexAbsoluteValue w := by
  first
  | exact _root_.complexAbsoluteValue_div_of_ne_zero
  | solve | apply _root_.complexAbsoluteValue_div_of_ne_zero <;> assumption

#print axioms recovered_39

noncomputable def recovered_40 :
    (ℂ → Option ℂ) × (ℂ → ℂ → Option ℂ) :=
  let reciprocal : ℂ → Option ℂ :=
    fun z =>
      if z = 0 then
        none
      else
        some (((((complexAbsoluteValue z) ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) * star z)
  (reciprocal, fun z w => (reciprocal w).map (fun wInv => z * wInv))

/-  Partial complex reciprocal: undefined at `0`, and otherwise given by
`|z|^{-2} \overline{z}`. -/

example : @recovered_40 = @_root_.complexReciprocalQuotientPartialData := rfl
#print axioms recovered_40

noncomputable def recovered_41 (z : ℂ) : Option ℂ :=
  complexReciprocalQuotientPartialData.1 z

/-  Partial complex quotient: for `z w : ℂ`, this is defined by mapping
`w` to its partial reciprocal and multiplying by `z`. -/

example : @recovered_41 = @_root_.complexReciprocalPartial := rfl
#print axioms recovered_41

noncomputable def recovered_42 (z w : ℂ) : Option ℂ :=
  complexReciprocalQuotientPartialData.2 z w

/-  Definition 4.6.10 (Complex exponential): for each `z ∈ ℂ`, the complex
exponential is defined by the power series
`exp(z) = ∑' n : ℕ, z^n / n!`. -/

example : @recovered_42 = @_root_.complexQuotientPartial := rfl
#print axioms recovered_42

noncomputable def recovered_43 (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (Nat.factorial n : ℂ)

/-  Theorem 4.6.1: for all `z, w ∈ ℂ`, one has
`exp(z + w) = exp(z) exp(w)`. -/

example : @recovered_43 = @_root_.complexExponential := rfl
#print axioms recovered_43

theorem recovered_44 (z w : ℂ) :
    Complex.exp (z + w) = Complex.exp z * Complex.exp w := by
  first
  | exact _root_.complex_exp_add
  | solve | apply _root_.complex_exp_add <;> assumption

#print axioms recovered_44

theorem recovered_45 (z : ℂ) :
    Complex.exp (star z) = star (Complex.exp z) := by
  first
  | exact _root_.complex_exp_conj
  | solve | apply _root_.complex_exp_conj <;> assumption

#print axioms recovered_45

lemma recovered_46 (z : ℂ) :
    |z.re| ≤ complexAbsoluteValue z := by
  first
  | exact _root_.helperForLemma_4_6_9_absRe_le_complexAbs
  | solve | apply _root_.helperForLemma_4_6_9_absRe_le_complexAbs <;> assumption

#print axioms recovered_46

lemma recovered_47 (z : ℂ) :
    -complexAbsoluteValue z ≤ z.re := by
  first
  | exact _root_.helperForLemma_4_6_9_negComplexAbs_le_re
  | solve | apply _root_.helperForLemma_4_6_9_negComplexAbs_le_re <;> assumption

#print axioms recovered_47

lemma recovered_48 (z : ℂ) :
    z.re ≤ complexAbsoluteValue z := by
  first
  | exact _root_.helperForLemma_4_6_9_re_le_complexAbs
  | solve | apply _root_.helperForLemma_4_6_9_re_le_complexAbs <;> assumption

#print axioms recovered_48

theorem recovered_49 (z : ℂ) :
    -complexAbsoluteValue z ≤ z.re ∧ z.re ≤ complexAbsoluteValue z := by
  first
  | exact _root_.realPart_le_complexAbsoluteValue
  | solve | apply _root_.realPart_le_complexAbsoluteValue <;> assumption

#print axioms recovered_49

lemma recovered_50 (z : ℂ) :
    |z.im| ≤ complexAbsoluteValue z := by
  first
  | exact _root_.helperForLemma_4_6_10_absIm_le_complexAbs
  | solve | apply _root_.helperForLemma_4_6_10_absIm_le_complexAbs <;> assumption

#print axioms recovered_50

lemma recovered_51 (z : ℂ) :
    -complexAbsoluteValue z ≤ z.im := by
  first
  | exact _root_.helperForLemma_4_6_10_negComplexAbs_le_im
  | solve | apply _root_.helperForLemma_4_6_10_negComplexAbs_le_im <;> assumption

#print axioms recovered_51

lemma recovered_52 (z : ℂ) :
    z.im ≤ complexAbsoluteValue z := by
  first
  | exact _root_.helperForLemma_4_6_10_im_le_complexAbs
  | solve | apply _root_.helperForLemma_4_6_10_im_le_complexAbs <;> assumption

#print axioms recovered_52

lemma recovered_53 (z : ℂ) :
    -complexAbsoluteValue z ≤ z.im ∧ z.im ≤ complexAbsoluteValue z := by
  first
  | exact _root_.imagPart_le_complexAbsoluteValue
  | solve | apply _root_.imagPart_le_complexAbsoluteValue <;> assumption

#print axioms recovered_53

lemma recovered_54 (z : ℂ) :
    complexAbsoluteValue z ≤ |z.re| + |z.im| := by
  first
  | exact _root_.complexAbsoluteValue_le_abs_re_add_abs_im
  | solve | apply _root_.complexAbsoluteValue_le_abs_re_add_abs_im <;> assumption

#print axioms recovered_54

lemma recovered_55 (z w : ℂ) :
    complexAbsoluteValue (z + w) ≤ complexAbsoluteValue z + complexAbsoluteValue w := by
  first
  | exact _root_.complexAbsoluteValue_add_le
  | solve | apply _root_.complexAbsoluteValue_add_le <;> assumption

#print axioms recovered_55

lemma recovered_56 (z w : ℂ) :
    complexAbsoluteValue (z + w) = complexAbsoluteValue z + complexAbsoluteValue w ↔
      SameRay ℝ z w := by
  first
  | exact _root_.helperForProposition_4_6_4_normEq_iff_sameRay
  | solve | apply _root_.helperForProposition_4_6_4_normEq_iff_sameRay <;> assumption

#print axioms recovered_56

lemma recovered_57 (z w : ℂ)
    (hz : z ≠ 0) (hw : w ≠ 0) (hzw : SameRay ℝ z w) :
    ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) * w := by
  first
  | exact _root_.helperForProposition_4_6_4_sameRay_to_existsPosMul
  | solve | apply _root_.helperForProposition_4_6_4_sameRay_to_existsPosMul <;> assumption

#print axioms recovered_57

lemma recovered_58 (z w : ℂ) :
    (∃ c : ℝ, 0 < c ∧ z = (c : ℂ) * w) →
      complexAbsoluteValue (z + w) = complexAbsoluteValue z + complexAbsoluteValue w := by
  first
  | exact _root_.helperForProposition_4_6_4_existsPosMul_to_normEq
  | solve | apply _root_.helperForProposition_4_6_4_existsPosMul_to_normEq <;> assumption

#print axioms recovered_58

theorem recovered_59 (z w : ℂ)
    (hz : z ≠ 0) (hw : w ≠ 0) :
    complexAbsoluteValue (z + w) = complexAbsoluteValue z + complexAbsoluteValue w ↔
      ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) * w := by
  first
  | exact _root_.complexAbsoluteValue_add_eq_add_iff_exists_pos_real_mul
  | solve | apply _root_.complexAbsoluteValue_add_eq_add_iff_exists_pos_real_mul <;> assumption

#print axioms recovered_59

lemma recovered_60
    (Pos : ℂ → Prop)
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hPosI : Pos Complex.I) :
    Pos (-(1 : ℂ)) := by
  first
  | exact _root_.helperForProposition_4_6_5_posNegOne_from_posI
  | solve | apply _root_.helperForProposition_4_6_5_posNegOne_from_posI <;> assumption

#print axioms recovered_60

lemma recovered_61
    (Pos Neg : ℂ → Prop)
    (hNegToPos : ∀ z : ℂ, Neg z → Pos (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hNegI : Neg Complex.I) :
    Pos (-(1 : ℂ)) := by
  first
  | exact _root_.helperForProposition_4_6_5_posNegOne_from_negI
  | solve | apply _root_.helperForProposition_4_6_5_posNegOne_from_negI <;> assumption

#print axioms recovered_61

lemma recovered_62
    (Pos Neg : ℂ → Prop)
    (hTrichotomy : ∀ z : ℂ, Pos z ∨ Neg z ∨ z = 0)
    (hNegToPos : ∀ z : ℂ, Neg z → Pos (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w)) :
    Pos (-(1 : ℂ)) := by
  first
  | exact _root_.helperForProposition_4_6_5_posNegOne
  | solve | apply _root_.helperForProposition_4_6_5_posNegOne <;> assumption

#print axioms recovered_62

lemma recovered_63
    (Pos Neg : ℂ → Prop)
    (hPosNegExclusive : ∀ z : ℂ, ¬ (Pos z ∧ Neg z))
    (hPosToNeg : ∀ z : ℂ, Pos z → Neg (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hPosNegOne : Pos (-(1 : ℂ))) :
    False := by
  first
  | exact _root_.helperForProposition_4_6_5_contradiction_from_posNegOne
  | solve | apply _root_.helperForProposition_4_6_5_contradiction_from_posNegOne <;> assumption

#print axioms recovered_63

theorem recovered_64 :
    ¬ ∃ Pos Neg : ℂ → Prop,
      (∀ z : ℂ,
        (Pos z ∨ Neg z ∨ z = 0) ∧
          ¬ (Pos z ∧ Neg z) ∧ ¬ (Pos z ∧ z = 0) ∧ ¬ (Neg z ∧ z = 0)) ∧
      (∀ z : ℂ, Pos z → Neg (-z)) ∧
      (∀ z : ℂ, Neg z → Pos (-z)) ∧
      (∀ z w : ℂ, Pos z → Pos w → Pos (z + w)) ∧
      (∀ z w : ℂ, Pos z → Pos w → Pos (z * w)) := by
  first
  | exact _root_.no_complex_positive_negative_zero_partition
  | solve | apply _root_.no_complex_positive_negative_zero_partition <;> assumption

#print axioms recovered_64

lemma recovered_65 (zSeq : ℕ → ℂ) (z : ℂ) :
    let d : ℂ → ℂ → ℝ := fun z₁ z₂ => ‖z₁ - z₂‖;
      ((∀ z₁ z₂ : ℂ, 0 ≤ d z₁ z₂) ∧
        (∀ z₁ z₂ : ℂ, d z₁ z₂ = 0 ↔ z₁ = z₂) ∧
        (∀ z₁ z₂ : ℂ, d z₁ z₂ = d z₂ z₁) ∧
        (∀ z₁ z₂ z₃ : ℂ, d z₁ z₃ ≤ d z₁ z₂ + d z₂ z₃)) ∧
        ((∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (zSeq n) z < ε) ↔
          Filter.Tendsto (fun n => (zSeq n).re) Filter.atTop (nhds z.re) ∧
            Filter.Tendsto (fun n => (zSeq n).im) Filter.atTop (nhds z.im)) := by
  first
  | exact _root_.complex_tendsto_iff_re_im_tendsto
  | solve | apply _root_.complex_tendsto_iff_re_im_tendsto <;> assumption

#print axioms recovered_65

lemma recovered_66 (zSeq wSeq : ℕ → ℂ) (z w c : ℂ)
    (hz : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    Filter.Tendsto (fun n => zSeq n + wSeq n) Filter.atTop (nhds (z + w)) ∧
    Filter.Tendsto (fun n => zSeq n - wSeq n) Filter.atTop (nhds (z - w)) ∧
    Filter.Tendsto (fun n => c * zSeq n) Filter.atTop (nhds (c * z)) ∧
    Filter.Tendsto (fun n => zSeq n * wSeq n) Filter.atTop (nhds (z * w)) := by
  first
  | exact _root_.helperForLemma_4_6_14_arith_tendsto_bundle
  | solve | apply _root_.helperForLemma_4_6_14_arith_tendsto_bundle <;> assumption

#print axioms recovered_66

lemma recovered_67 (zSeq : ℕ → ℂ) (z : ℂ)
    (hz : Filter.Tendsto zSeq Filter.atTop (nhds z)) :
    Filter.Tendsto (fun n => star (zSeq n)) Filter.atTop (nhds (star z)) := by
  first
  | exact _root_.helperForLemma_4_6_14_star_tendsto
  | solve | apply _root_.helperForLemma_4_6_14_star_tendsto <;> assumption

#print axioms recovered_67

lemma recovered_68 (zSeq wSeq : ℕ → ℂ) (z w : ℂ)
    (hz : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    (∀ n : ℕ, wSeq n ≠ 0) → w ≠ 0 →
      Filter.Tendsto (fun n => zSeq n / wSeq n) Filter.atTop (nhds (z / w)) := by
  first
  | exact _root_.helperForLemma_4_6_14_div_tendsto
  | solve | apply _root_.helperForLemma_4_6_14_div_tendsto <;> assumption

#print axioms recovered_68

lemma recovered_69 (zSeq wSeq : ℕ → ℂ) (z w c : ℂ)
    (hz : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    Filter.Tendsto (fun n => zSeq n + wSeq n) Filter.atTop (nhds (z + w)) ∧
    Filter.Tendsto (fun n => zSeq n - wSeq n) Filter.atTop (nhds (z - w)) ∧
    Filter.Tendsto (fun n => c * zSeq n) Filter.atTop (nhds (c * z)) ∧
    Filter.Tendsto (fun n => zSeq n * wSeq n) Filter.atTop (nhds (z * w)) ∧
    Filter.Tendsto (fun n => star (zSeq n)) Filter.atTop (nhds (star z)) ∧
    ((∀ n : ℕ, wSeq n ≠ 0) → w ≠ 0 →
      Filter.Tendsto (fun n => zSeq n / wSeq n) Filter.atTop (nhds (z / w))) := by
  first
  | exact _root_.complex_limit_laws
  | solve | apply _root_.complex_limit_laws <;> assumption

#print axioms recovered_69
end Section06
end Chap04



end Recovery_F_07cd047a3002e7a9495f3161
