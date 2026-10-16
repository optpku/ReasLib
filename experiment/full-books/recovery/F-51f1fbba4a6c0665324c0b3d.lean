import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section02_part5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_51f1fbba4a6c0665324c0b3d







open Filter Topology
open scoped Matrix
open scoped BigOperators
open scoped Pointwise

section Chap05
section Section02

lemma recovered_0 {a b : ℝ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) (hfin : S.Finite)
    (hfg : ∀ x ∈ Set.Icc a b \ S, g x = f x) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |g x| ≤ M := by
  first
  | exact _root_.bounded_of_eq_off_finite
  | solve | apply _root_.bounded_of_eq_off_finite <;> assumption

#print axioms recovered_0

lemma recovered_1 {a b : ℝ} {h : ℝ → ℝ}
    (hab : a ≤ b) (hzero : ∀ x ∈ Set.Icc a b, h x = 0) :
    ∃ hh : RiemannIntegrableOn h a b, riemannIntegral h a b hh = 0 := by
  first
  | exact _root_.riemannIntegral_eq_zero_of_eq_zero_on_Icc
  | solve | apply _root_.riemannIntegral_eq_zero_of_eq_zero_on_Icc <;> assumption

#print axioms recovered_1

lemma recovered_2 {a b : ℝ} (P : IntervalPartition a b) (i : Fin P.n) :
    Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) ⊆ Set.Icc a b := by
  first
  | exact _root_.intervalPartition_subinterval_subset
  | solve | apply _root_.intervalPartition_subinterval_subset <;> assumption

#print axioms recovered_2

lemma recovered_3 {a b : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (P : IntervalPartition a b) (i : Fin P.n)
    (hmax : ∀ x ∈ Set.Icc a b, h x ≤ M) :
    upperTag h P i ≤ M := by
  first
  | exact _root_.upperTag_le_of_bound
  | solve | apply _root_.upperTag_le_of_bound <;> assumption

#print axioms recovered_3

lemma recovered_4 {a b : ℝ} {h : ℝ → ℝ} {M : ℝ}
    (P : IntervalPartition a b) (i : Fin P.n)
    (hmin : ∀ x ∈ Set.Icc a b, -M ≤ h x) :
    -M ≤ lowerTag h P i := by
  first
  | exact _root_.lowerTag_ge_of_bound
  | solve | apply _root_.lowerTag_ge_of_bound <;> assumption

#print axioms recovered_4

lemma recovered_5 {a b : ℝ} {h : ℝ → ℝ} {M : ℝ} {P : IntervalPartition a b}
    (hmin : ∀ x ∈ Set.Icc a b, -M ≤ h x)
    (hmax : ∀ x ∈ Set.Icc a b, h x ≤ M) (i : Fin P.n) :
    upperTag h P i - lowerTag h P i ≤ 2 * M := by
  first
  | exact _root_.tag_gap_le_two_M
  | solve | apply _root_.tag_gap_le_two_M <;> assumption

#print axioms recovered_5

lemma recovered_6 {n : ℕ} (h : n = 2) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = f ⟨0, by simp [h]⟩ + f ⟨1, by simp [h]⟩ := by
  first
  | exact _root_.sum_fin_two_eq
  | solve | apply _root_.sum_fin_two_eq <;> assumption

#print axioms recovered_6

lemma recovered_7 {a b : ℝ} {h : ℝ → ℝ} {M δ : ℝ}
    (P : IntervalPartition a b) (hP : P.n = 2)
    (hzero :
      upperTag h P ⟨1, by simp [hP]⟩ = 0 ∧
        lowerTag h P ⟨1, by simp [hP]⟩ = 0)
    (htag0 :
      upperTag h P ⟨0, by simp [hP]⟩ - lowerTag h P ⟨0, by simp [hP]⟩ ≤ 2 * M)
    (hdelta0 : P.delta ⟨0, by simp [hP]⟩ = δ) :
    upperDarbouxSum h P - lowerDarbouxSum h P ≤ 2 * M * δ := by
  first
  | exact _root_.upper_lower_gap_two_steps_right_zero
  | solve | apply _root_.upper_lower_gap_two_steps_right_zero <;> assumption

#print axioms recovered_7

lemma recovered_8 {a b : ℝ} {h : ℝ → ℝ} {M δ : ℝ}
    (P : IntervalPartition a b) (hP : P.n = 2)
    (hzero :
      upperTag h P ⟨0, by simp [hP]⟩ = 0 ∧
        lowerTag h P ⟨0, by simp [hP]⟩ = 0)
    (htag1 :
      upperTag h P ⟨1, by simp [hP]⟩ - lowerTag h P ⟨1, by simp [hP]⟩ ≤ 2 * M)
    (hdelta1 : P.delta ⟨1, by simp [hP]⟩ = δ) :
    upperDarbouxSum h P - lowerDarbouxSum h P ≤ 2 * M * δ := by
  first
  | exact _root_.upper_lower_gap_two_steps_left_zero
  | solve | apply _root_.upper_lower_gap_two_steps_left_zero <;> assumption

#print axioms recovered_8

lemma recovered_9 {α M δ ε : ℝ}
    (hMpos : 0 < M) (hδ_le : δ ≤ ε / (4 * M))
    (hgap : α ≤ 2 * M * δ) (hε : 0 < ε) : α < ε := by
  exact _root_.gap_lt_of_le_twoM_delta (α := α) (M := M) (δ := δ) (ε := ε) hMpos hδ_le hgap hε

#print axioms recovered_9

lemma recovered_10 {α M δ ε : ℝ}
    (hMpos : 0 < M) (hδ_le : δ ≤ ε / (8 * M))
    (hgap : α ≤ 4 * M * δ) (hε : 0 < ε) : α < ε := by
  exact _root_.gap_lt_of_le_fourM_delta (α := α) (M := M) (δ := δ) (ε := ε) hMpos hδ_le hgap hε

#print axioms recovered_10
end Section02
end Chap05



end Recovery_F_51f1fbba4a6c0665324c0b3d
