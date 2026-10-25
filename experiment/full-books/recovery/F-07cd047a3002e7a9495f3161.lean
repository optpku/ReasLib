import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section06
import ReasLib.Algebra.Complex.Order
import ReasLib.Analysis.Complex.Partial
import ReasLib.Analysis.Complex.Triangle
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_07cd047a3002e7a9495f3161

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap04
section Section06

                                                                     
                                                                    
                                                          

abbrev recovered_0 : Type := ℂ

                                                                                

example : @recovered_0 = (by first | exact @_root_.complexNumbers | (apply _root_.complexNumbers <;> assumption) | (intros; apply _root_.complexNumbers <;> assumption)) := rfl
#print axioms recovered_0
abbrev complexNumbers : Type := ℂ

                                                                                

theorem recovered_1 (z : ℂ) :
    ∃ a b : ℝ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  exact ⟨z.re, z.im, (Complex.re_add_im z).symm⟩

#print axioms recovered_1
alias «complexNumbers_exists_real_imag» := recovered_1

lemma recovered_2 (z : ℂ) :
    ∃ p : ℝ × ℝ, z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  refine ⟨(z.re, z.im), ?_⟩
  simpa using (Complex.re_add_im z).symm

/-  Helper for Lemma 4.6.2: any representation `z = a + bi` must use
`a = Re(z)` and `b = Im(z)`. -/

#print axioms recovered_2
alias «helperForLemma_4_6_2_canonicalDecompositionExists» := recovered_2

lemma recovered_3 {z : ℂ} {p : ℝ × ℝ}
    (h : z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :
    p.1 = z.re ∧ p.2 = z.im := by
  have hRe : z.re = p.1 := by
    exact (congrArg Complex.re h).trans (by simp)
  have hIm : z.im = p.2 := by
    exact (congrArg Complex.im h).trans (by simp)
  exact ⟨hRe.symm, hIm.symm⟩

/-  Helper for Lemma 4.6.2: the pair `(Re z, Im z)` is the unique coefficient
pair in a decomposition `z = a + bi`. -/

#print axioms recovered_3
alias «helperForLemma_4_6_2_coordinatesFromRepresentation» := recovered_3

lemma recovered_4 (z : ℂ) (p : ℝ × ℝ)
    (h : z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :
    p = (z.re, z.im) := by
  rcases helperForLemma_4_6_2_coordinatesFromRepresentation h with ⟨h1, h2⟩
  exact Prod.ext h1 h2

/-  Helper for Lemma 4.6.2: the imaginary unit squares to `-1`. -/

#print axioms recovered_4
alias «helperForLemma_4_6_2_uniqueDecompositionPair» := recovered_4

lemma recovered_5 :
    Complex.I ^ 2 = (-1 : ℂ) := by
  first
  | exact _root_.Complex.I_sq
  | solve | apply _root_.Complex.I_sq <;> assumption
  | solve | symm; apply _root_.Complex.I_sq <;> assumption

#print axioms recovered_5
alias «helperForLemma_4_6_2_iSquared» := recovered_5

lemma recovered_6 (z : ℂ) :
    -z = ((-1 : ℂ) * z) := by
  first
  | exact _root_.neg_one_mul
  | exact _root_.neg_one_mul (z := z)
  | solve | apply _root_.neg_one_mul <;> assumption
  | solve | symm; apply _root_.neg_one_mul <;> assumption

#print axioms recovered_6
alias «helperForLemma_4_6_2_negEqualsNegOneMul» := recovered_6

theorem recovered_7 :
    (∀ z : ℂ, ∃! p : ℝ × ℝ, z = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∧
    Complex.I ^ 2 = (-1 : ℂ) ∧
    (∀ z : ℂ, -z = ((-1 : ℂ) * z)) := by
  first
  | exact _root_.complex_unique_decomposition_i_sq_and_neg_mul
  | solve | apply _root_.complex_unique_decomposition_i_sq_and_neg_mul <;> assumption
  | solve | symm; apply _root_.complex_unique_decomposition_i_sq_and_neg_mul <;> assumption

#print axioms recovered_7
alias «complex_unique_decomposition_i_sq_and_neg_mul» := recovered_7

abbrev recovered_8 : Type := ℝ × ℝ

                                                               

example : @recovered_8 = (by first | exact @_root_.complexNumbersAsPairs | (apply _root_.complexNumbersAsPairs <;> assumption) | (intros; apply _root_.complexNumbersAsPairs <;> assumption)) := rfl
#print axioms recovered_8
abbrev complexNumbersAsPairs : Type := ℝ × ℝ

                                                               

abbrev recovered_9 (z w : complexNumbersAsPairs) : complexNumbersAsPairs :=
  (z.1 + w.1, z.2 + w.2)

                                                               

example : @recovered_9 = (by first | exact @_root_.complexPairAdd | (apply _root_.complexPairAdd <;> assumption) | (intros; apply _root_.complexPairAdd <;> assumption)) := rfl
#print axioms recovered_9
abbrev complexPairAdd (z w : complexNumbersAsPairs) : complexNumbersAsPairs :=
  (z.1 + w.1, z.2 + w.2)

                                                               

abbrev recovered_10 (z : complexNumbersAsPairs) : complexNumbersAsPairs :=
  (-z.1, -z.2)

                                                 

example : @recovered_10 = (by first | exact @_root_.complexPairNeg | (apply _root_.complexPairNeg <;> assumption) | (intros; apply _root_.complexPairNeg <;> assumption)) := rfl
#print axioms recovered_10
abbrev complexPairNeg (z : complexNumbersAsPairs) : complexNumbersAsPairs :=
  (-z.1, -z.2)

                                                 

abbrev recovered_11 : complexNumbersAsPairs := (0, 0)

                                                                               
                                                                           
                                                                    

example : @recovered_11 = (by first | exact @_root_.complexPairZero | (apply _root_.complexPairZero <;> assumption) | (intros; apply _root_.complexPairZero <;> assumption)) := rfl
#print axioms recovered_11
abbrev complexPairZero : complexNumbersAsPairs := (0, 0)

                                                                               
                                                                           
                                                                    

def recovered_12 :
    (complexNumbersAsPairs → complexNumbersAsPairs → complexNumbersAsPairs) ×
      (complexNumbersAsPairs → complexNumbersAsPairs) × complexNumbersAsPairs :=
  (complexPairAdd, complexPairNeg, complexPairZero)

                                                                             
                                                                                
                                                                     
                                                                         

example : @recovered_12 = (by first | exact @_root_.complexPairAddNegZeroData | (apply _root_.complexPairAddNegZeroData <;> assumption) | (intros; apply _root_.complexPairAddNegZeroData <;> assumption)) := rfl
#print axioms recovered_12
abbrev complexPairAddNegZeroData :
    (complexNumbersAsPairs → complexNumbersAsPairs → complexNumbersAsPairs) ×
      (complexNumbersAsPairs → complexNumbersAsPairs) × complexNumbersAsPairs :=
  (complexPairAdd, complexPairNeg, complexPairZero)

                                                                             
                                                                                
                                                                     
                                                                         

theorem recovered_13 :
    (∀ z₁ z₂ : ℂ, z₁ + z₂ = z₂ + z₁) ∧
    (∀ z₁ z₂ z₃ : ℂ, (z₁ + z₂) + z₃ = z₁ + (z₂ + z₃)) ∧
    (∀ z₁ : ℂ, z₁ + 0 = z₁ ∧ 0 + z₁ = z₁) ∧
    (∀ z₁ : ℂ, z₁ + (-z₁) = 0 ∧ (-z₁) + z₁ = 0) := by
  first
  | exact _root_.complex_addition_abelian_group_axioms
  | solve | apply _root_.complex_addition_abelian_group_axioms <;> assumption
  | solve | symm; apply _root_.complex_addition_abelian_group_axioms <;> assumption

#print axioms recovered_13
alias «complex_addition_abelian_group_axioms» := recovered_13

def recovered_14 :
    (complexNumbersAsPairs → complexNumbersAsPairs → complexNumbersAsPairs) ×
      complexNumbersAsPairs :=
  (fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1), (1, 0))

                                                                             
                                                           

example : @recovered_14 = (by first | exact @_root_.complexPairMulOneData | (apply _root_.complexPairMulOneData <;> assumption) | (intros; apply _root_.complexPairMulOneData <;> assumption)) := rfl
#print axioms recovered_14
abbrev complexPairMulOneData :
    (complexNumbersAsPairs → complexNumbersAsPairs → complexNumbersAsPairs) ×
      complexNumbersAsPairs :=
  (fun z w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1), (1, 0))

                                                                             
                                                           

def recovered_15 : ℝ → ℂ :=
  fun x => (x : ℂ)

                                                                          
                                          

example : @recovered_15 = (by first | exact @_root_.Complex.ofReal | (apply _root_.Complex.ofReal <;> assumption) | (intros; apply _root_.Complex.ofReal <;> assumption)) := rfl
#print axioms recovered_15
abbrev realToComplexEmbedding : ℝ → ℂ :=
  fun x => (x : ℂ)

                                                                          
                                          

theorem recovered_16 :
    (∀ x y : ℝ, x = y ↔ realToComplexEmbedding x = realToComplexEmbedding y) ∧
    (∀ x₁ x₂ : ℝ,
      realToComplexEmbedding (x₁ + x₂) =
        realToComplexEmbedding x₁ + realToComplexEmbedding x₂) ∧
    (∀ x : ℝ, realToComplexEmbedding (-x) = -realToComplexEmbedding x) ∧
    (∀ x₁ x₂ : ℝ,
      realToComplexEmbedding (x₁ * x₂) =
        realToComplexEmbedding x₁ * realToComplexEmbedding x₂) := by
  constructor
  · intro x y
    simpa [realToComplexEmbedding]
  constructor
  · intro x₁ x₂
    simpa [realToComplexEmbedding]
  constructor
  · intro x
    simpa [realToComplexEmbedding]
  · intro x₁ x₂
    simpa [realToComplexEmbedding]

/-  Definition 4.6.6 (Imaginary unit): the imaginary unit is the complex number
`i ∈ ℂ` defined by `i := (0, 1)`. -/

#print axioms recovered_16
alias «realToComplexEmbedding_respects_operations» := recovered_16

def recovered_17 : ℂ :=
  ⟨0, 1⟩

                                                                 

example : @recovered_17 = (by first | exact @_root_.Complex.I | (apply _root_.Complex.I <;> assumption) | (intros; apply _root_.Complex.I <;> assumption)) := rfl
#print axioms recovered_17
abbrev imaginaryUnit : ℂ :=
  ⟨0, 1⟩

                                                                 

def recovered_18 (z : ℂ) : Prop :=
  z.im = 0

                                                                        

example : @recovered_18 = (by first | exact @_root_.IsRealComplex | (apply _root_.IsRealComplex <;> assumption) | (intros; apply _root_.IsRealComplex <;> assumption)) := rfl
#print axioms recovered_18
abbrev IsRealComplex (z : ℂ) : Prop :=
  z.im = 0

                                                                        

def recovered_19 (z : ℂ) : Prop :=
  z.re = 0

                                                                                
                                                                           
                                                       
                              

example : @recovered_19 = (by first | exact @_root_.IsPurelyImaginaryComplex | (apply _root_.IsPurelyImaginaryComplex <;> assumption) | (intros; apply _root_.IsPurelyImaginaryComplex <;> assumption)) := rfl
#print axioms recovered_19
abbrev IsPurelyImaginaryComplex (z : ℂ) : Prop :=
  z.re = 0

                                                                                
                                                                           
                                                       
                              

theorem recovered_20 (z : ℂ) :
    z = (z.re : ℂ) + Complex.I * (z.im : ℂ) ∧
    (IsRealComplex z ↔ z.im = 0) ∧
    (IsPurelyImaginaryComplex z ↔ z.re = 0) ∧
    star z = (z.re : ℂ) - Complex.I * (z.im : ℂ) := by
  first
  | exact _root_.complex_real_imaginary_parts_and_conjugate
  | exact _root_.complex_real_imaginary_parts_and_conjugate (z := z)
  | solve | apply _root_.complex_real_imaginary_parts_and_conjugate <;> assumption
  | solve | symm; apply _root_.complex_real_imaginary_parts_and_conjugate <;> assumption

#print axioms recovered_20
alias «complex_real_imaginary_parts_and_conjugate» := recovered_20

lemma recovered_21 (z : ℂ) :
    (z.re : ℂ) = (z + star z) / (2 : ℂ) := by
  first
  | exact _root_.Complex.re_eq_add_conj
  | exact _root_.Complex.re_eq_add_conj (z := z)
  | solve | apply _root_.Complex.re_eq_add_conj <;> assumption
  | solve | symm; apply _root_.Complex.re_eq_add_conj <;> assumption

#print axioms recovered_21
alias «helperForProposition_4_6_2_re_eq_add_star» := recovered_21

lemma recovered_22 (z : ℂ) :
    (z.im : ℂ) = (z - star z) / ((2 : ℂ) * Complex.I) := by
  first
  | exact _root_.Complex.im_eq_sub_conj
  | exact _root_.Complex.im_eq_sub_conj (z := z)
  | solve | apply _root_.Complex.im_eq_sub_conj <;> assumption
  | solve | symm; apply _root_.Complex.im_eq_sub_conj <;> assumption

#print axioms recovered_22
alias «helperForProposition_4_6_2_im_eq_sub_star» := recovered_22

theorem recovered_23 (z : ℂ) :
    ((z.re : ℂ) = (z + star z) / (2 : ℂ)) ∧
    ((z.im : ℂ) = (z - star z) / ((2 : ℂ) * Complex.I)) := by
  first
  | exact _root_.complex_re_and_im_eq_conjugate_formulas
  | exact _root_.complex_re_and_im_eq_conjugate_formulas (z := z)
  | solve | apply _root_.complex_re_and_im_eq_conjugate_formulas <;> assumption
  | solve | symm; apply _root_.complex_re_and_im_eq_conjugate_formulas <;> assumption

#print axioms recovered_23
alias «complex_re_and_im_eq_conjugate_formulas» := recovered_23

lemma recovered_24 (z w : ℂ) :
    star (z + w) = star z + star w ∧
    star (-z) = -star z ∧
    star (z * w) = star z * star w := by
  constructor
  · simpa using (starRingEnd ℂ).map_add z w
  constructor
  · simpa using (starRingEnd ℂ).map_neg z
  · simpa using (starRingEnd ℂ).map_mul z w
#print axioms recovered_24
alias «helperForLemma_4_6_3_conj_add_neg_mul» := recovered_24

lemma recovered_25 (z : ℂ) :
    star (star z) = z := by
  first
  | exact _root_.star_star
  | exact _root_.star_star (z := z)
  | solve | apply _root_.star_star <;> assumption
  | solve | symm; apply _root_.star_star <;> assumption

#print axioms recovered_25
alias «helperForLemma_4_6_3_conj_involutive» := recovered_25

lemma recovered_26 (z w : ℂ) :
    star z = star w ↔ z = w := by
  first
  | exact _root_.star_inj
  | exact _root_.star_inj (z := z) (w := w)
  | solve | apply _root_.star_inj <;> assumption
  | solve | symm; apply _root_.star_inj <;> assumption

#print axioms recovered_26
alias «helperForLemma_4_6_3_conj_eq_iff_eq» := recovered_26

lemma recovered_27 (z : ℂ) :
    star z = z ↔ IsRealComplex z := by
  first
  | exact _root_.Complex.conj_eq_iff_im
  | exact _root_.Complex.conj_eq_iff_im (z := z)
  | solve | apply _root_.Complex.conj_eq_iff_im <;> assumption
  | solve | symm; apply _root_.Complex.conj_eq_iff_im <;> assumption

#print axioms recovered_27
alias «helperForLemma_4_6_3_conj_fixed_iff_isReal» := recovered_27

theorem recovered_28 (z w : ℂ) :
    star (z + w) = star z + star w ∧
    star (-z) = -star z ∧
    star (z * w) = star z * star w ∧
    star (star z) = z ∧
    (star z = star w ↔ z = w) ∧
    (star z = z ↔ IsRealComplex z) := by
  first
  | exact _root_.complex_conjugation_involution
  | exact _root_.complex_conjugation_involution (z := z) (w := w)
  | solve | apply _root_.complex_conjugation_involution <;> assumption
  | solve | symm; apply _root_.complex_conjugation_involution <;> assumption

#print axioms recovered_28
alias «complex_conjugation_involution» := recovered_28

noncomputable abbrev recovered_29 (z : ℂ) : ℝ :=
  ‖z‖

                                                                         
                            

example : @recovered_29 = (by first | exact @_root_.complexAbsoluteValue | (apply _root_.complexAbsoluteValue <;> assumption) | (intros; apply _root_.complexAbsoluteValue <;> assumption)) := rfl
#print axioms recovered_29
noncomputable abbrev complexAbsoluteValue (z : ℂ) : ℝ :=
  ‖z‖

                                                                         
                            

theorem recovered_30 (z : ℂ) :
    0 ≤ complexAbsoluteValue z := by
  first
  | exact _root_.norm_nonneg
  | exact _root_.norm_nonneg (z := z)
  | solve | apply _root_.norm_nonneg <;> assumption
  | solve | symm; apply _root_.norm_nonneg <;> assumption

#print axioms recovered_30
alias «complexAbsoluteValue_nonnegative» := recovered_30

theorem recovered_31 (z : ℂ) :
    complexAbsoluteValue z = 0 ↔ z = 0 := by
  first
  | exact _root_.norm_eq_zero
  | exact _root_.norm_eq_zero (z := z)
  | solve | apply _root_.norm_eq_zero <;> assumption
  | solve | symm; apply _root_.norm_eq_zero <;> assumption

#print axioms recovered_31
alias «complexAbsoluteValue_eq_zero_iff» := recovered_31

lemma recovered_32 (z : ℂ) :
    z * star z = (Complex.normSq z : ℂ) := by
  first
  | exact _root_.Complex.mul_conj
  | exact _root_.Complex.mul_conj (z := z)
  | solve | apply _root_.Complex.mul_conj <;> assumption
  | solve | symm; apply _root_.Complex.mul_conj <;> assumption

#print axioms recovered_32
alias «helperForLemma_4_6_6_mulConj_eq_normSqCast» := recovered_32

lemma recovered_33 (z : ℂ) :
    (z * star z).re = Complex.normSq z := by
  simpa using congrArg Complex.re (helperForLemma_4_6_6_mulConj_eq_normSqCast z)
#print axioms recovered_33
alias «helperForLemma_4_6_6_mulConj_re_eq_normSq» := recovered_33

lemma recovered_34 (z : ℂ) :
    (z * star z).re = (complexAbsoluteValue z) ^ 2 := by
  calc
    (z * star z).re = Complex.normSq z :=
      helperForLemma_4_6_6_mulConj_re_eq_normSq z
    _ = (complexAbsoluteValue z) ^ 2 := by
      simpa [complexAbsoluteValue] using (Complex.normSq_eq_norm_sq z)
#print axioms recovered_34
alias «helperForLemma_4_6_6_mulConj_re_eq_absSq» := recovered_34

lemma recovered_35 (z : ℂ) :
    Real.sqrt ((complexAbsoluteValue z) ^ 2) = complexAbsoluteValue z := by
  calc
    Real.sqrt ((complexAbsoluteValue z) ^ 2) = |complexAbsoluteValue z| := by
      simpa using (Real.sqrt_sq_eq_abs (complexAbsoluteValue z))
    _ = complexAbsoluteValue z := by
      exact abs_of_nonneg (complexAbsoluteValue_nonnegative z)

/-  Lemma 4.6.6: for every `z ∈ ℂ`, we have `z * \overline{z} = |z|^2`.
In particular, `|z| = sqrt (z * \overline{z})`, interpreted in Lean as
`|z| = sqrt ((z * \overline{z}).re)`. -/

#print axioms recovered_35
alias «helperForLemma_4_6_6_sqrt_absSq_eq_absValue» := recovered_35

theorem recovered_36 (z : ℂ) :
    z * star z = ((complexAbsoluteValue z) ^ 2 : ℂ) ∧
    complexAbsoluteValue z = Real.sqrt ((z * star z).re) := by
  first
  | exact _root_.complex_mul_conj_eq_abs_sq_and_abs_eq_sqrt
  | exact _root_.complex_mul_conj_eq_abs_sq_and_abs_eq_sqrt (z := z)
  | solve | apply _root_.complex_mul_conj_eq_abs_sq_and_abs_eq_sqrt <;> assumption
  | solve | symm; apply _root_.complex_mul_conj_eq_abs_sq_and_abs_eq_sqrt <;> assumption

#print axioms recovered_36
alias «complex_mul_conj_eq_abs_sq_and_abs_eq_sqrt» := recovered_36

lemma recovered_37 (z w : ℂ) :
    complexAbsoluteValue (z * w) = complexAbsoluteValue z * complexAbsoluteValue w := by
  first
  | exact _root_.norm_mul
  | exact _root_.norm_mul (z := z) (w := w)
  | solve | apply _root_.norm_mul <;> assumption
  | solve | symm; apply _root_.norm_mul <;> assumption

#print axioms recovered_37
alias «complexAbsoluteValue_mul» := recovered_37

lemma recovered_38 (z : ℂ) :
    complexAbsoluteValue (star z) = complexAbsoluteValue z := by
  first
  | exact _root_.norm_star
  | exact _root_.norm_star (z := z)
  | solve | apply _root_.norm_star <;> assumption
  | solve | symm; apply _root_.norm_star <;> assumption

#print axioms recovered_38
alias «complexAbsoluteValue_conj» := recovered_38

theorem recovered_39 (z w : ℂ) :
    w ≠ 0 → complexAbsoluteValue (z / w) = complexAbsoluteValue z / complexAbsoluteValue w := by
  first
  | exact _root_.complexAbsoluteValue_div_of_ne_zero
  | exact _root_.complexAbsoluteValue_div_of_ne_zero (z := z) (w := w)
  | solve | apply _root_.complexAbsoluteValue_div_of_ne_zero <;> assumption
  | solve | symm; apply _root_.complexAbsoluteValue_div_of_ne_zero <;> assumption

#print axioms recovered_39
alias «complexAbsoluteValue_div_of_ne_zero» := recovered_39

noncomputable def recovered_40 :
    (ℂ → Option ℂ) × (ℂ → ℂ → Option ℂ) :=
  let reciprocal : ℂ → Option ℂ :=
    fun z =>
      if z = 0 then
        none
      else
        some (((((complexAbsoluteValue z) ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) * star z)
  (reciprocal, fun z w => (reciprocal w).map (fun wInv => z * wInv))

                                                                        
                           

example : @recovered_40 = (by first | exact @_root_.complexReciprocalQuotientPartialData | (apply _root_.complexReciprocalQuotientPartialData <;> assumption) | (intros; apply _root_.complexReciprocalQuotientPartialData <;> assumption)) := rfl
#print axioms recovered_40
noncomputable abbrev complexReciprocalQuotientPartialData :
    (ℂ → Option ℂ) × (ℂ → ℂ → Option ℂ) :=
  let reciprocal : ℂ → Option ℂ :=
    fun z =>
      if z = 0 then
        none
      else
        some (((((complexAbsoluteValue z) ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) * star z)
  (reciprocal, fun z w => (reciprocal w).map (fun wInv => z * wInv))

                                                                        
                           

noncomputable def recovered_41 (z : ℂ) : Option ℂ :=
  complexReciprocalQuotientPartialData.1 z

                                                                       
                                                        

example : @recovered_41 = (by first | exact @_root_.Complex.reciprocalPartial | (apply _root_.Complex.reciprocalPartial <;> assumption) | (intros; apply _root_.Complex.reciprocalPartial <;> assumption)) := rfl
#print axioms recovered_41
noncomputable abbrev complexReciprocalPartial (z : ℂ) : Option ℂ :=
  complexReciprocalQuotientPartialData.1 z

                                                                       
                                                        

noncomputable def recovered_42 (z w : ℂ) : Option ℂ :=
  complexReciprocalQuotientPartialData.2 z w

                                                                          
                                          
                                 

example : @recovered_42 = (by first | exact @_root_.Complex.quotientPartial | (apply _root_.Complex.quotientPartial <;> assumption) | (intros; apply _root_.Complex.quotientPartial <;> assumption)) := rfl
#print axioms recovered_42
noncomputable abbrev complexQuotientPartial (z w : ℂ) : Option ℂ :=
  complexReciprocalQuotientPartialData.2 z w

                                                                          
                                          
                                 

noncomputable def recovered_43 (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (Nat.factorial n : ℂ)

                                              
                                

example : @recovered_43 = (by first | exact @_root_.complexExponential | (apply _root_.complexExponential <;> assumption) | (intros; apply _root_.complexExponential <;> assumption)) := rfl
#print axioms recovered_43
noncomputable abbrev complexExponential (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (Nat.factorial n : ℂ)

                                              
                                

theorem recovered_44 (z w : ℂ) :
    Complex.exp (z + w) = Complex.exp z * Complex.exp w := by
  first
  | exact _root_.Complex.exp_add
  | exact _root_.Complex.exp_add (z := z) (w := w)
  | solve | apply _root_.Complex.exp_add <;> assumption
  | solve | symm; apply _root_.Complex.exp_add <;> assumption

#print axioms recovered_44
alias «complex_exp_add» := recovered_44

theorem recovered_45 (z : ℂ) :
    Complex.exp (star z) = star (Complex.exp z) := by
  first
  | exact _root_.Complex.exp_conj
  | exact _root_.Complex.exp_conj (z := z)
  | solve | apply _root_.Complex.exp_conj <;> assumption
  | solve | symm; apply _root_.Complex.exp_conj <;> assumption

#print axioms recovered_45
alias «complex_exp_conj» := recovered_45

lemma recovered_46 (z : ℂ) :
    |z.re| ≤ complexAbsoluteValue z := by
  first
  | exact _root_.Complex.abs_re_le_norm
  | exact _root_.Complex.abs_re_le_norm (z := z)
  | solve | apply _root_.Complex.abs_re_le_norm <;> assumption
  | solve | symm; apply _root_.Complex.abs_re_le_norm <;> assumption

#print axioms recovered_46
alias «helperForLemma_4_6_9_absRe_le_complexAbs» := recovered_46

lemma recovered_47 (z : ℂ) :
    -complexAbsoluteValue z ≤ z.re := by
  exact (abs_le.mp (helperForLemma_4_6_9_absRe_le_complexAbs z)).1

/-  Helper for Lemma 4.6.9: the real part is bounded above by the complex
absolute value. -/

#print axioms recovered_47
alias «helperForLemma_4_6_9_negComplexAbs_le_re» := recovered_47

lemma recovered_48 (z : ℂ) :
    z.re ≤ complexAbsoluteValue z := by
  first
  | exact _root_.Complex.re_le_norm
  | exact _root_.Complex.re_le_norm (z := z)
  | solve | apply _root_.Complex.re_le_norm <;> assumption
  | solve | symm; apply _root_.Complex.re_le_norm <;> assumption

#print axioms recovered_48
alias «helperForLemma_4_6_9_re_le_complexAbs» := recovered_48

theorem recovered_49 (z : ℂ) :
    -complexAbsoluteValue z ≤ z.re ∧ z.re ≤ complexAbsoluteValue z := by
  first
  | exact _root_.realPart_le_complexAbsoluteValue
  | exact _root_.realPart_le_complexAbsoluteValue (z := z)
  | solve | apply _root_.realPart_le_complexAbsoluteValue <;> assumption
  | solve | symm; apply _root_.realPart_le_complexAbsoluteValue <;> assumption

#print axioms recovered_49
alias «realPart_le_complexAbsoluteValue» := recovered_49

lemma recovered_50 (z : ℂ) :
    |z.im| ≤ complexAbsoluteValue z := by
  first
  | exact _root_.Complex.abs_im_le_norm
  | exact _root_.Complex.abs_im_le_norm (z := z)
  | solve | apply _root_.Complex.abs_im_le_norm <;> assumption
  | solve | symm; apply _root_.Complex.abs_im_le_norm <;> assumption

#print axioms recovered_50
alias «helperForLemma_4_6_10_absIm_le_complexAbs» := recovered_50

lemma recovered_51 (z : ℂ) :
    -complexAbsoluteValue z ≤ z.im := by
  exact (abs_le.mp (helperForLemma_4_6_10_absIm_le_complexAbs z)).1

/-  Helper for Lemma 4.6.10: the imaginary part is bounded above by the complex
absolute value. -/

#print axioms recovered_51
alias «helperForLemma_4_6_10_negComplexAbs_le_im» := recovered_51

lemma recovered_52 (z : ℂ) :
    z.im ≤ complexAbsoluteValue z := by
  first
  | exact _root_.Complex.im_le_norm
  | exact _root_.Complex.im_le_norm (z := z)
  | solve | apply _root_.Complex.im_le_norm <;> assumption
  | solve | symm; apply _root_.Complex.im_le_norm <;> assumption

#print axioms recovered_52
alias «helperForLemma_4_6_10_im_le_complexAbs» := recovered_52

lemma recovered_53 (z : ℂ) :
    -complexAbsoluteValue z ≤ z.im ∧ z.im ≤ complexAbsoluteValue z := by
  first
  | exact _root_.imagPart_le_complexAbsoluteValue
  | exact _root_.imagPart_le_complexAbsoluteValue (z := z)
  | solve | apply _root_.imagPart_le_complexAbsoluteValue <;> assumption
  | solve | symm; apply _root_.imagPart_le_complexAbsoluteValue <;> assumption

#print axioms recovered_53
alias «imagPart_le_complexAbsoluteValue» := recovered_53

lemma recovered_54 (z : ℂ) :
    complexAbsoluteValue z ≤ |z.re| + |z.im| := by
  first
  | exact _root_.Complex.norm_le_abs_re_add_abs_im
  | exact _root_.Complex.norm_le_abs_re_add_abs_im (z := z)
  | solve | apply _root_.Complex.norm_le_abs_re_add_abs_im <;> assumption
  | solve | symm; apply _root_.Complex.norm_le_abs_re_add_abs_im <;> assumption

#print axioms recovered_54
alias «complexAbsoluteValue_le_abs_re_add_abs_im» := recovered_54

lemma recovered_55 (z w : ℂ) :
    complexAbsoluteValue (z + w) ≤ complexAbsoluteValue z + complexAbsoluteValue w := by
  first
  | exact _root_.norm_add_le
  | exact _root_.norm_add_le (z := z) (w := w)
  | solve | apply _root_.norm_add_le <;> assumption
  | solve | symm; apply _root_.norm_add_le <;> assumption

#print axioms recovered_55
alias «complexAbsoluteValue_add_le» := recovered_55

lemma recovered_56 (z w : ℂ) :
    complexAbsoluteValue (z + w) = complexAbsoluteValue z + complexAbsoluteValue w ↔
      SameRay ℝ z w := by
  first
  | exact _root_.sameRay_iff_norm_add
  | exact _root_.sameRay_iff_norm_add (z := z) (w := w)
  | solve | apply _root_.sameRay_iff_norm_add <;> assumption
  | solve | symm; apply _root_.sameRay_iff_norm_add <;> assumption

#print axioms recovered_56
alias «helperForProposition_4_6_4_normEq_iff_sameRay» := recovered_56

lemma recovered_57 (z w : ℂ)
    (hz : z ≠ 0) (hw : w ≠ 0) (hzw : SameRay ℝ z w) :
    ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) * w := by
  first
  | exact _root_.SameRay.exists_pos_right
  | exact _root_.SameRay.exists_pos_right (z := z) (w := w) (hz := hz) (hw := hw) (hzw := hzw)
  | solve | apply _root_.SameRay.exists_pos_right <;> assumption
  | solve | symm; apply _root_.SameRay.exists_pos_right <;> assumption

#print axioms recovered_57
alias «helperForProposition_4_6_4_sameRay_to_existsPosMul» := recovered_57

lemma recovered_58 (z w : ℂ) :
    (∃ c : ℝ, 0 < c ∧ z = (c : ℂ) * w) →
      complexAbsoluteValue (z + w) = complexAbsoluteValue z + complexAbsoluteValue w := by
  intro h
  rcases h with ⟨c, hc, hz⟩
  have hz' : z = c • w := by
    simpa [Algebra.smul_def] using hz
  have hRay : SameRay ℝ z w := by
    rw [hz']
    exact SameRay.sameRay_pos_smul_left w hc
  exact (helperForProposition_4_6_4_normEq_iff_sameRay z w).2 hRay

/-  Proposition 4.6.4: for nonzero complex numbers `z` and `w`,
`|z + w| = |z| + |w|` if and only if there exists a real number `c > 0`
such that `z = c w`. -/

#print axioms recovered_58
alias «helperForProposition_4_6_4_existsPosMul_to_normEq» := recovered_58

theorem recovered_59 (z w : ℂ)
    (hz : z ≠ 0) (hw : w ≠ 0) :
    complexAbsoluteValue (z + w) = complexAbsoluteValue z + complexAbsoluteValue w ↔
      ∃ c : ℝ, 0 < c ∧ z = (c : ℂ) * w := by
  first
  | exact _root_.Complex.norm_add_eq_iff_exists_pos_real_mul
  | exact _root_.Complex.norm_add_eq_iff_exists_pos_real_mul (z := z) (w := w) (hz := hz) (hw := hw)
  | solve | apply _root_.Complex.norm_add_eq_iff_exists_pos_real_mul <;> assumption
  | solve | symm; apply _root_.Complex.norm_add_eq_iff_exists_pos_real_mul <;> assumption

#print axioms recovered_59
alias «complexAbsoluteValue_add_eq_add_iff_exists_pos_real_mul» := recovered_59

lemma recovered_60
    (Pos : ℂ → Prop)
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hPosI : Pos Complex.I) :
    Pos (-(1 : ℂ)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_pos_I")
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_pos_I") (Pos := Pos) (hMulPos := hMulPos) (hPosI := hPosI)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_pos_I") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_pos_I") <;> assumption

#print axioms recovered_60
alias «helperForProposition_4_6_5_posNegOne_from_posI» := recovered_60

lemma recovered_61
    (Pos Neg : ℂ → Prop)
    (hNegToPos : ∀ z : ℂ, Neg z → Pos (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hNegI : Neg Complex.I) :
    Pos (-(1 : ℂ)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_neg_I")
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_neg_I") (Pos := Pos) (Neg := Neg) (hNegToPos := hNegToPos) (hMulPos := hMulPos) (hNegI := hNegI)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_neg_I") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_neg_I") <;> assumption

#print axioms recovered_61
alias «helperForProposition_4_6_5_posNegOne_from_negI» := recovered_61

lemma recovered_62
    (Pos Neg : ℂ → Prop)
    (hTrichotomy : ∀ z : ℂ, Pos z ∨ Neg z ∨ z = 0)
    (hNegToPos : ∀ z : ℂ, Neg z → Pos (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w)) :
    Pos (-(1 : ℂ)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_trichotomy")
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_trichotomy") (Pos := Pos) (Neg := Neg) (hTrichotomy := hTrichotomy) (hNegToPos := hNegToPos) (hMulPos := hMulPos)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_trichotomy") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.pos_neg_one_of_trichotomy") <;> assumption

#print axioms recovered_62
alias «helperForProposition_4_6_5_posNegOne» := recovered_62

lemma recovered_63
    (Pos Neg : ℂ → Prop)
    (hPosNegExclusive : ∀ z : ℂ, ¬ (Pos z ∧ Neg z))
    (hPosToNeg : ∀ z : ℂ, Pos z → Neg (-z))
    (hMulPos : ∀ z w : ℂ, Pos z → Pos w → Pos (z * w))
    (hPosNegOne : Pos (-(1 : ℂ))) :
    False := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.false_of_pos_neg_one")
  | exact (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.false_of_pos_neg_one") (Pos := Pos) (Neg := Neg) (hPosNegExclusive := hPosNegExclusive) (hPosToNeg := hPosToNeg) (hMulPos := hMulPos) (hPosNegOne := hPosNegOne)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.false_of_pos_neg_one") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Algebra.Complex.Order.0.Complex.false_of_pos_neg_one") <;> assumption

#print axioms recovered_63
alias «helperForProposition_4_6_5_contradiction_from_posNegOne» := recovered_63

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
  | exact _root_.Complex.not_exists_positive_negative_zero_partition
  | solve | apply _root_.Complex.not_exists_positive_negative_zero_partition <;> assumption
  | solve | symm; apply _root_.Complex.not_exists_positive_negative_zero_partition <;> assumption

#print axioms recovered_64
alias «no_complex_positive_negative_zero_partition» := recovered_64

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
  | exact _root_.complex_tendsto_iff_re_im_tendsto (zSeq := zSeq) (z := z)
  | solve | apply _root_.complex_tendsto_iff_re_im_tendsto <;> assumption
  | solve | symm; apply _root_.complex_tendsto_iff_re_im_tendsto <;> assumption

#print axioms recovered_65
alias «complex_tendsto_iff_re_im_tendsto» := recovered_65

lemma recovered_66 (zSeq wSeq : ℕ → ℂ) (z w c : ℂ)
    (hz : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    Filter.Tendsto (fun n => zSeq n + wSeq n) Filter.atTop (nhds (z + w)) ∧
    Filter.Tendsto (fun n => zSeq n - wSeq n) Filter.atTop (nhds (z - w)) ∧
    Filter.Tendsto (fun n => c * zSeq n) Filter.atTop (nhds (c * z)) ∧
    Filter.Tendsto (fun n => zSeq n * wSeq n) Filter.atTop (nhds (z * w)) := by
  constructor
  · exact hz.add hw
  constructor
  · exact hz.sub hw
  constructor
  · exact hz.const_mul c
  · exact hz.mul hw
#print axioms recovered_66
alias «helperForLemma_4_6_14_arith_tendsto_bundle» := recovered_66

lemma recovered_67 (zSeq : ℕ → ℂ) (z : ℂ)
    (hz : Filter.Tendsto zSeq Filter.atTop (nhds z)) :
    Filter.Tendsto (fun n => star (zSeq n)) Filter.atTop (nhds (star z)) := by
  first
  | exact _root_.Filter.Tendsto.star
  | exact _root_.Filter.Tendsto.star (zSeq := zSeq) (z := z) (hz := hz)
  | solve | apply _root_.Filter.Tendsto.star <;> assumption
  | solve | symm; apply _root_.Filter.Tendsto.star <;> assumption

#print axioms recovered_67
alias «helperForLemma_4_6_14_star_tendsto» := recovered_67

lemma recovered_68 (zSeq wSeq : ℕ → ℂ) (z w : ℂ)
    (hz : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hw : Filter.Tendsto wSeq Filter.atTop (nhds w)) :
    (∀ n : ℕ, wSeq n ≠ 0) → w ≠ 0 →
      Filter.Tendsto (fun n => zSeq n / wSeq n) Filter.atTop (nhds (z / w)) := by
  intro _ hw0
  exact hz.div hw hw0

/-  Lemma 4.6.14 (Complex limit laws): if `zₙ → z` and `wₙ → w` in `ℂ`, then
`zₙ + wₙ → z + w`, `zₙ - wₙ → z - w`, `c zₙ → c z`, `zₙ wₙ → z w`, and
`conj zₙ → conj z`; moreover, if `wₙ ≠ 0` for all `n` and `w ≠ 0`, then
`zₙ / wₙ → z / w`. -/

#print axioms recovered_68
alias «helperForLemma_4_6_14_div_tendsto» := recovered_68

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
  | exact _root_.complex_limit_laws (zSeq := zSeq) (wSeq := wSeq) (z := z) (w := w) (c := c) (hz := hz) (hw := hw)
  | solve | apply _root_.complex_limit_laws <;> assumption
  | solve | symm; apply _root_.complex_limit_laws <;> assumption

#print axioms recovered_69
alias «complex_limit_laws» := recovered_69
end Section06
end Chap04



end Recovery_F_07cd047a3002e7a9495f3161
