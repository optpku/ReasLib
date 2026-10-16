import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section04_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_42a8e5f9b7b476c3859733f5




section Chap05
section Section04

/-  Helper for Lemma 5.4.6: Fejér polynomial on `AddCircle (1 : ℝ)` with frequency
cutoff `N`. -/

noncomputable def recovered_0 (N : ℕ) :
    C(AddCircle (1 : ℝ), ℂ) :=
  Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun k =>
      ((((N + 1 - Int.natAbs k : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))) • fourierCharacter k)

/-  Helper for Lemma 5.4.6: the Fejér polynomial is a trigonometric polynomial. -/

example : @recovered_0 = @_root_.helperForLemma_5_4_6_fejerPolynomial := rfl
#print axioms recovered_0

lemma recovered_1 (N : ℕ) :
    IsTrigonometricPolynomial (helperForLemma_5_4_6_fejerPolynomial N) := by
  first
  | exact _root_.helperForLemma_5_4_6_fejer_isTrig
  | solve | apply _root_.helperForLemma_5_4_6_fejer_isTrig <;> assumption

#print axioms recovered_1

lemma recovered_2 (k : ℤ) :
    (∫ y in Set.Icc (0 : ℝ) 1, fourierCharacter k (y : AddCircle (1 : ℝ)))
      = (if k = 0 then (1 : ℂ) else 0) := by
  first
  | exact _root_.helperForLemma_5_4_6_intervalIntegral_fourierCharacter_eq_ite
  | solve | apply _root_.helperForLemma_5_4_6_intervalIntegral_fourierCharacter_eq_ite <;> assumption

#print axioms recovered_2

lemma recovered_3 (N : ℕ) :
    (∫ y in Set.Icc (0 : ℝ) 1, helperForLemma_5_4_6_fejerPolynomial N (y : AddCircle (1 : ℝ)))
      = Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (fun k =>
            ((((N + 1 - Int.natAbs k : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
              (∫ y in Set.Icc (0 : ℝ) 1, fourierCharacter k (y : AddCircle (1 : ℝ))))) := by
  first
  | exact _root_.helperForLemma_5_4_6_fejerIntegral_as_weightedCharacterSum
  | solve | apply _root_.helperForLemma_5_4_6_fejerIntegral_as_weightedCharacterSum <;> assumption

#print axioms recovered_3

lemma recovered_4 (N : ℕ) :
    (∫ y in Set.Icc (0 : ℝ) 1, helperForLemma_5_4_6_fejerPolynomial N (y : AddCircle (1 : ℝ)))
      = (1 : ℂ) := by
  first
  | exact _root_.helperForLemma_5_4_6_fejer_mass_one
  | solve | apply _root_.helperForLemma_5_4_6_fejer_mass_one <;> assumption

#print axioms recovered_4

lemma recovered_5
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ N : ℕ, C / (N + 1 : ℝ) < ε := by
  first
  | exact _root_.helperForLemma_5_4_6_chooseIndexFromTailBound
  | solve | apply _root_.helperForLemma_5_4_6_chooseIndexFromTailBound <;> assumption

#print axioms recovered_5

lemma recovered_6 (i j m : ℕ) :
    ((i : ℤ) - (j : ℤ) = (m : ℤ)) ↔ i = j + m := by
  first
  | exact _root_.helperForLemma_5_4_6_intDiff_eq_natShift
  | solve | apply _root_.helperForLemma_5_4_6_intDiff_eq_natShift <;> assumption

#print axioms recovered_6

lemma recovered_7 (i j m : ℕ) :
    ((i : ℤ) - (j : ℤ) = - (m : ℤ)) ↔ j = i + m := by
  first
  | exact _root_.helperForLemma_5_4_6_intDiff_eq_negNatShift
  | solve | apply _root_.helperForLemma_5_4_6_intDiff_eq_negNatShift <;> assumption

#print axioms recovered_7

lemma recovered_8 (N m : ℕ) :
    ((Finset.product (Finset.range (N + 1)) (Finset.range (N + 1))).filter
      (fun p : ℕ × ℕ => p.1 = p.2 + m)).card = N + 1 - m := by
  first
  | exact _root_.helperForLemma_5_4_6_pairCount_nonnegShift
  | solve | apply _root_.helperForLemma_5_4_6_pairCount_nonnegShift <;> assumption

#print axioms recovered_8

lemma recovered_9 (N m : ℕ) :
    ((Finset.product (Finset.range (N + 1)) (Finset.range (N + 1))).filter
      (fun p : ℕ × ℕ => p.2 = p.1 + m)).card = N + 1 - m := by
  first
  | exact _root_.helperForLemma_5_4_6_pairCount_nonnegShift_swapped
  | solve | apply _root_.helperForLemma_5_4_6_pairCount_nonnegShift_swapped <;> assumption

#print axioms recovered_9

lemma recovered_10 (N : ℕ) (k : ℤ) :
    ((Finset.product (Finset.range (N + 1)) (Finset.range (N + 1))).filter
      (fun p : ℕ × ℕ => ((p.1 : ℤ) - (p.2 : ℤ) = k))).card = N + 1 - Int.natAbs k := by
  first
  | exact _root_.helperForLemma_5_4_6_pairCount_eq_weight
  | solve | apply _root_.helperForLemma_5_4_6_pairCount_eq_weight <;> assumption

#print axioms recovered_10

lemma recovered_11
    (N i j : ℕ)
    (hi : i ∈ Finset.range (N + 1))
    (hj : j ∈ Finset.range (N + 1)) :
    ((i : ℤ) - (j : ℤ)) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  first
  | exact _root_.helperForLemma_5_4_6_diff_mem_Icc
  | solve | apply _root_.helperForLemma_5_4_6_diff_mem_Icc <;> assumption

#print axioms recovered_11

lemma recovered_12
    (N : ℕ) (z : ℂ) :
    Finset.sum (Finset.range (N + 1))
      (fun i => Finset.sum (Finset.range (N + 1)) (fun j => z ^ i * star (z ^ j)))
      =
    Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k =>
        Finset.sum
          ((Finset.product (Finset.range (N + 1)) (Finset.range (N + 1))).filter
            (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k))
          (fun p => z ^ p.1 * star (z ^ p.2))) := by
  first
  | exact _root_.helperForLemma_5_4_6_doubleRangeSum_groupByDifference
  | solve | apply _root_.helperForLemma_5_4_6_doubleRangeSum_groupByDifference <;> assumption

#print axioms recovered_12

lemma recovered_13
    (x : ℝ) (i j : ℕ) (k : ℤ)
    (hDiff : ((i : ℤ) - (j : ℤ) = k)) :
    let z : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x))
    z ^ i * star (z ^ j)
      = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
  first
  | exact _root_.helperForLemma_5_4_6_expTerm_onDifferenceFiber
  | solve | apply _root_.helperForLemma_5_4_6_expTerm_onDifferenceFiber <;> assumption

#print axioms recovered_13

lemma recovered_14
    (N : ℕ) (x : ℝ) :
    let z : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x))
    Finset.sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k =>
        (((N + 1 - Int.natAbs k : ℕ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))))
      = Finset.sum (Finset.range (N + 1))
          (fun i => Finset.sum (Finset.range (N + 1))
            (fun j => z ^ i * star (z ^ j))) := by
  first
  | exact _root_.helperForLemma_5_4_6_weightedIccSum_eq_doubleRangeSum
  | solve | apply _root_.helperForLemma_5_4_6_weightedIccSum_eq_doubleRangeSum <;> assumption

#print axioms recovered_14

lemma recovered_15
    (N : ℕ) (x : ℝ) :
    let z : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x))
    let D : ℂ := ((1 : ℂ) / ((N + 1 : ℕ) : ℂ)) *
      (Finset.sum (Finset.range (N + 1))
        (fun i => Finset.sum (Finset.range (N + 1))
          (fun j => z ^ i * star (z ^ j))) )
    helperForLemma_5_4_6_fejerPolynomial N (x : AddCircle (1 : ℝ)) = D := by
  first
  | exact _root_.helperForLemma_5_4_6_fejerCoeff_weightedSum_eq_doubleGeomSum
  | solve | apply _root_.helperForLemma_5_4_6_fejerCoeff_weightedSum_eq_doubleGeomSum <;> assumption

#print axioms recovered_15

lemma recovered_16
    (N : ℕ) (z : ℂ) :
    let S : ℂ := Finset.sum (Finset.range (N + 1)) (fun j => z ^ j)
    let D : ℂ := ((1 : ℂ) / ((N + 1 : ℕ) : ℂ)) *
      (Finset.sum (Finset.range (N + 1))
        (fun i => Finset.sum (Finset.range (N + 1))
          (fun j => z ^ i * star (z ^ j))) )
    D.re = ((1 : ℝ) / (N + 1 : ℝ)) * ‖S‖ ^ 2 ∧ D.im = 0 := by
  first
  | exact _root_.helperForLemma_5_4_6_doubleGeomSum_eq_normSq_geomSum
  | solve | apply _root_.helperForLemma_5_4_6_doubleGeomSum_eq_normSq_geomSum <;> assumption

#print axioms recovered_16

lemma recovered_17
    (N : ℕ) (x : ℝ) :
    (helperForLemma_5_4_6_fejerPolynomial N (x : AddCircle (1 : ℝ))).re
      = ((1 : ℝ) / (N + 1 : ℝ)) *
          ‖Finset.sum (Finset.range (N + 1))
            (fun j => (Complex.exp (Complex.I * (2 * Real.pi * x))) ^ j)‖ ^ 2 ∧
    (helperForLemma_5_4_6_fejerPolynomial N (x : AddCircle (1 : ℝ))).im = 0 := by
  first
  | exact _root_.helperForLemma_5_4_6_fejer_eval_eq_normSqGeometricSum
  | solve | apply _root_.helperForLemma_5_4_6_fejer_eval_eq_normSqGeometricSum <;> assumption

#print axioms recovered_17

lemma recovered_18
    (N : ℕ) (x : ℝ)
    (hx : Complex.exp (Complex.I * (2 * Real.pi * x)) ≠ 1) :
    ‖Finset.sum (Finset.range (N + 1))
      (fun j => (Complex.exp (Complex.I * (2 * Real.pi * x))) ^ j)‖
      ≤ 2 / ‖Complex.exp (Complex.I * (2 * Real.pi * x)) - 1‖ := by
  first
  | exact _root_.helperForLemma_5_4_6_geomSum_norm_le_two_div_normExpSubOne
  | solve | apply _root_.helperForLemma_5_4_6_geomSum_norm_le_two_div_normExpSubOne <;> assumption

#print axioms recovered_18

lemma recovered_19
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < (1 / 2 : ℝ)) :
    ∃ mδ > 0,
      ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 - δ →
        mδ ≤ ‖Complex.exp (Complex.I * (2 * Real.pi * x)) - 1‖ := by
  first
  | exact _root_.helperForLemma_5_4_6_annulus_expSubOne_lowerBound
  | solve | apply _root_.helperForLemma_5_4_6_annulus_expSubOne_lowerBound <;> assumption

#print axioms recovered_19

lemma recovered_20
    {δ mδ : ℝ} (hmδ : 0 < mδ)
    (hLower : ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 - δ →
      mδ ≤ ‖Complex.exp (Complex.I * (2 * Real.pi * x)) - 1‖)
    (N : ℕ) (x : ℝ) (hxδ : δ ≤ |x|) (hx1 : |x| ≤ 1 - δ) :
    ‖helperForLemma_5_4_6_fejerPolynomial N (x : AddCircle (1 : ℝ))‖
      ≤ (4 / (mδ ^ 2)) / (N + 1 : ℝ) := by
  first
  | exact _root_.helperForLemma_5_4_6_fejer_tailBound_from_formula
  | solve | apply _root_.helperForLemma_5_4_6_fejer_tailBound_from_formula <;> assumption

#print axioms recovered_20

lemma recovered_21
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < (1 / 2 : ℝ)) :
    (∀ N : ℕ,
      ∀ x : AddCircle (1 : ℝ),
        (helperForLemma_5_4_6_fejerPolynomial N x).im = 0 ∧
          0 ≤ (helperForLemma_5_4_6_fejerPolynomial N x).re) ∧
      ∃ Cδ > 0,
        ∀ N : ℕ,
        ∀ x : ℝ,
          δ ≤ |x| → |x| ≤ 1 - δ →
            ‖helperForLemma_5_4_6_fejerPolynomial N (x : AddCircle (1 : ℝ))‖
              ≤ Cδ / (N + 1 : ℝ) := by
  first
  | exact _root_.helperForLemma_5_4_6_fejer_real_nonneg_and_tailBound
  | solve | apply _root_.helperForLemma_5_4_6_fejer_real_nonneg_and_tailBound <;> assumption

#print axioms recovered_21

lemma recovered_22
    (ε δ : ℝ) (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < (1 / 2 : ℝ)) :
    ∃ N : ℕ, IsPeriodicApproximationToIdentity ε δ (helperForLemma_5_4_6_fejerPolynomial N) := by
  first
  | exact _root_.helperForLemma_5_4_6_exists_fejerPeriodicApproximation
  | solve | apply _root_.helperForLemma_5_4_6_exists_fejerPeriodicApproximation <;> assumption

#print axioms recovered_22

lemma recovered_23
    (ε δ : ℝ) (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < (1 / 2 : ℝ)) :
    ∃ P : C(AddCircle (1 : ℝ), ℂ),
      IsTrigonometricPolynomial P ∧ IsPeriodicApproximationToIdentity ε δ P := by
  first
  | exact _root_.exists_trigonometricPolynomial_isPeriodicApproximationToIdentity
  | solve | apply _root_.exists_trigonometricPolynomial_isPeriodicApproximationToIdentity <;> assumption

#print axioms recovered_23
end Section04
end Chap05



end Recovery_F_42a8e5f9b7b476c3859733f5
