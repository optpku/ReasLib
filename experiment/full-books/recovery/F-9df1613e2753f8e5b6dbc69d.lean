import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section02
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9df1613e2753f8e5b6dbc69d



universe u v

section Chap01
section Section02

/-  Theorem 1.2.1: There exists an ordered field `ℝ` with the least-upper-bound
property containing the rationals `ℚ`; such a structure is unique up to an
order-preserving field isomorphism. -/

theorem recovered_0 :
    ∃ (R : Type) (hF : Field R) (hL : LinearOrder R) (hS : IsStrictOrderedRing R), by
      let _ : Field R := hF
      let _ : LinearOrder R := hL
      let _ : IsStrictOrderedRing R := hS
      exact
        (∀ {E : Set R}, E.Nonempty → BddAbove E → ∃ supE, IsLUB E supE) ∧
          Function.Injective (fun q : ℚ => (q : R)) := by
  first
  | exact _root_.real_exists_complete_ordered_field
  | solve | apply _root_.real_exists_complete_ordered_field <;> assumption

#print axioms recovered_0

theorem recovered_1
    (R : Type u) [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R]
    (S : Type v) [Field S] [ConditionallyCompleteLinearOrder S] [IsStrictOrderedRing S] :
    Nonempty (R ≃+* S) := by
  exact ⟨(ConditionallyCompleteLinearOrderedField.inducedOrderRingIso R S).toRingEquiv⟩

#print axioms recovered_1

theorem recovered_2 {x : ℝ} (h : ∀ ε > 0, x ≤ ε) : x ≤ 0 := by
  first
  | exact _root_.real_le_zero_of_le_pos
  | solve | apply _root_.real_le_zero_of_le_pos <;> assumption

#print axioms recovered_2

theorem recovered_3 : ∃! r : ℝ, 0 < r ∧ r ^ 2 = (2 : ℝ) := by
  first
  | exact _root_.exists_unique_pos_sq_eq_two
  | solve | apply _root_.exists_unique_pos_sq_eq_two <;> assumption

#print axioms recovered_3

noncomputable def recovered_4 : ℝ := Real.sqrt 2

/-  The element `sqrtTwo` is positive and squares to `2`, matching the defining
property of `√2`. -/

example : @recovered_4 = @_root_.sqrtTwo := rfl
#print axioms recovered_4

lemma recovered_5 : 0 < sqrtTwo ∧ sqrtTwo ^ 2 = (2 : ℝ) := by
  first
  | exact _root_.sqrtTwo_spec
  | solve | apply _root_.sqrtTwo_spec <;> assumption

#print axioms recovered_5

lemma recovered_6 {r : ℝ} (hr : 0 < r ∧ r ^ 2 = (2 : ℝ)) : r = sqrtTwo := by
  first
  | exact _root_.sqrtTwo_unique
  | solve | apply _root_.sqrtTwo_unique <;> assumption

#print axioms recovered_6

theorem recovered_7 :
    (∀ x y : ℝ, 0 < x → ∃ n : ℕ, (n : ℝ) * x > y) ∧
      (∀ x y : ℝ, x < y → ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < y) := by
  first
  | exact _root_.archimedean_and_rat_dense
  | solve | apply _root_.archimedean_and_rat_dense <;> assumption

#print axioms recovered_7

theorem recovered_8 :
    sInf (Set.range fun n : ℕ => (1 : ℝ) / (n.succ : ℝ)) = (0 : ℝ) := by
  first
  | exact _root_.inf_nat_inv_eq_zero
  | solve | apply _root_.inf_nat_inv_eq_zero <;> assumption

#print axioms recovered_8

theorem recovered_9 {A : Set ℝ} (hA : A.Nonempty) :
    (∀ x, BddAbove A → sSup ((fun a => x + a) '' A) = x + sSup A) ∧
      (∀ x, BddBelow A → sInf ((fun a => x + a) '' A) = x + sInf A) ∧
        (∀ {x : ℝ}, 0 < x → BddAbove A →
          sSup ((fun a => x * a) '' A) = x * sSup A) ∧
          (∀ {x : ℝ}, 0 < x → BddBelow A →
            sInf ((fun a => x * a) '' A) = x * sInf A) ∧
            (∀ {x : ℝ}, x < 0 → BddBelow A →
              sSup ((fun a => x * a) '' A) = x * sInf A) ∧
              (∀ {x : ℝ}, x < 0 → BddAbove A →
                sInf ((fun a => x * a) '' A) = x * sSup A) := by
  first
  | exact _root_.sup_inf_arithmetic
  | solve | apply _root_.sup_inf_arithmetic <;> assumption

#print axioms recovered_9

theorem recovered_10 {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) :
    BddAbove A ∧ BddBelow B ∧ sSup A ≤ sInf B := by
  first
  | exact _root_.sup_le_inf_of_forall_le
  | solve | apply _root_.sup_le_inf_of_forall_le <;> assumption

#print axioms recovered_10

lemma recovered_11 {S : Set ℝ} (hS : S.Nonempty) (hSb : BddAbove S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ S, sSup S - ε < x ∧ x ≤ sSup S := by
  first
  | exact _root_.exists_mem_between_sub_sup
  | solve | apply _root_.exists_mem_between_sub_sup <;> assumption

#print axioms recovered_11

noncomputable def recovered_12 (A : Set ℝ) : EReal :=
  sSup (Set.image (fun x : ℝ => (x : EReal)) A)

/-  (i) The extended supremum of the empty set is `-∞`. -/

example : @recovered_12 = @_root_.extendedSup := rfl
#print axioms recovered_12

lemma recovered_13 : extendedSup (∅ : Set ℝ) = (⊥ : EReal) := by
  first
  | exact _root_.extendedSup_empty
  | solve | apply _root_.extendedSup_empty <;> assumption

#print axioms recovered_13

lemma recovered_14 {A : Set ℝ} (hA : ¬ BddAbove A) :
    extendedSup A = (⊤ : EReal) := by
  first
  | exact _root_.extendedSup_not_bddAbove
  | solve | apply _root_.extendedSup_not_bddAbove <;> assumption

#print axioms recovered_14

noncomputable def recovered_15 (A : Set ℝ) : EReal :=
  sInf (Set.image (fun x : ℝ => (x : EReal)) A)

/-  (iii) The extended infimum of the empty set is `∞`. -/

example : @recovered_15 = @_root_.extendedInf := rfl
#print axioms recovered_15

lemma recovered_16 : extendedInf (∅ : Set ℝ) = (⊤ : EReal) := by
  first
  | exact _root_.extendedInf_empty
  | solve | apply _root_.extendedInf_empty <;> assumption

#print axioms recovered_16

lemma recovered_17 {A : Set ℝ} (hA : ¬ BddBelow A) :
    extendedInf A = (⊥ : EReal) := by
  first
  | exact _root_.extendedInf_not_bddBelow
  | solve | apply _root_.extendedInf_not_bddBelow <;> assumption

#print axioms recovered_17
end Section02
end Chap01



end Recovery_F_9df1613e2753f8e5b6dbc69d
