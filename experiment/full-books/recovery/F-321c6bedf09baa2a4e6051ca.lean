import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_1
import ReasLib.Analysis.InnerProductSpace.Symmetric
import ReasLib.Analysis.Matrix.Diag
import ReasLib.Analysis.Matrix.DoublyStochastic
import ReasLib.Analysis.Matrix.Fan
import ReasLib.Analysis.Matrix.Spectrum
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import ReasLib.LinearAlgebra.Matrix.Permutation
import ReasLib.Order.Rearrangement
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_321c6bedf09baa2a4e6051ca

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



                                                                               

open Matrix
open scoped Matrix

noncomputable section

section

variable {n : ℕ}

local notation "Mₙ" => Matrix (Fin n) (Fin n) ℝ
local notation "𝕊" => selfAdjoint.submodule ℝ (Mₙ)

                                                                                                
                                                                        

lemma recovered_0 {A B : Mₙ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : Monovary hA.eigenvalues hB.eigenvalues := by
  first
  | exact _root_.hermitian_eigenvalues_monovary
  | exact _root_.hermitian_eigenvalues_monovary (A := A) (B := B) (hA := hA) (hB := hB)
  | solve | apply _root_.hermitian_eigenvalues_monovary <;> assumption
  | solve | symm; apply _root_.hermitian_eigenvalues_monovary <;> assumption

#print axioms recovered_0
alias «hermitian_eigenvalues_monovary» := recovered_0

noncomputable def recovered_1 (A : Mₙ) (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

                                                                                            

theorem recovered_owner_equation_1 (A : Mₙ) (hA : A.IsHermitian) : recovered_1 (A := A) (hA := hA) = (_root_.symmetric_eigenvalue_function ⟨A, hA⟩) := by rfl
#print axioms recovered_owner_equation_1
#print axioms recovered_1
noncomputable abbrev ordered_hermitian_eigenvalues (A : Mₙ) (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

                                                                                            

lemma recovered_2 (A : Mₙ) (hA : A.IsHermitian) :
    Antitone (ordered_hermitian_eigenvalues A hA) := by
  intro i j hij
                                                                                             
  rw [ordered_hermitian_eigenvalues, ordered_hermitian_eigenvalues]
  exact hA.eigenvalues₀_antitone (by simpa using hij)
#print axioms recovered_2
alias «ordered_hermitian_eigenvalues_antitone» := recovered_2

lemma recovered_3 :
    ∃ σ : Equiv.Perm (Fin n), ∀ {A : Mₙ} (hA : A.IsHermitian),
      hA.eigenvalues = ordered_hermitian_eigenvalues A hA ∘ σ := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    { toFun := Fin.cast (Fintype.card_fin n).symm
      invFun := Fin.cast (Fintype.card_fin n)
      left_inv := by
        intro i
        simp
      right_inv := by
        intro i
        simp }
  refine ⟨e.trans c.symm, ?_⟩
  intro A hA
                                                                     
  ext i
  simp [Matrix.IsHermitian.eigenvalues, ordered_hermitian_eigenvalues, e, c, Function.comp_def]
#print axioms recovered_3
alias «exists_ordered_hermitian_eigenvalues_reindex_perm» := recovered_3

lemma recovered_4
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (fun i j : Fin n => (Q i j)^2 : Mₙ) ∈ doublyStochastic ℝ (Fin n) := by
  first
  | exact _root_.orthogonal_entrywise_sq_mem_doubly_stochastic
  | exact _root_.orthogonal_entrywise_sq_mem_doubly_stochastic (Q := Q)
  | solve | apply _root_.orthogonal_entrywise_sq_mem_doubly_stochastic <;> assumption
  | solve | symm; apply _root_.orthogonal_entrywise_sq_mem_doubly_stochastic <;> assumption

#print axioms recovered_4
alias «orthogonal_entrywise_sq_mem_doubly_stochastic» := recovered_4

lemma recovered_5 (y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    (((Q : Mₙ) * diagonal y * ((Q : Mₙ)ᵀ)) i i) = ∑ j, (Q i j)^2 * y j := by
  first
  | exact _root_.diagonal_conj_entry
  | exact _root_.diagonal_conj_entry (y := y) (Q := Q) (i := i)
  | solve | apply _root_.diagonal_conj_entry <;> assumption
  | solve | symm; apply _root_.diagonal_conj_entry <;> assumption

#print axioms recovered_5
alias «diagonal_conj_entry» := recovered_5

lemma recovered_6 (x y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    trace (diagonal x * (Q : Mₙ) * diagonal y * ((Q : Mₙ)ᵀ)) =
      dotProduct x ((fun i j : Fin n => (Q i j)^2 : Mₙ) *ᵥ y) := by
  first
  | exact _root_.orthogonal_trace_reduction
  | exact _root_.orthogonal_trace_reduction (x := x) (y := y) (Q := Q)
  | solve | apply _root_.orthogonal_trace_reduction <;> assumption
  | solve | symm; apply _root_.orthogonal_trace_reduction <;> assumption

#print axioms recovered_6
alias «orthogonal_trace_reduction» := recovered_6

lemma recovered_7 (x y : Fin n → ℝ) (P : Mₙ)
    (hxy : Monovary x y) (hP : P ∈ doublyStochastic ℝ (Fin n)) :
    dotProduct x (P *ᵥ y) ≤ dotProduct x y := by
  first
  | exact _root_.doubly_stochastic_dotProduct_le_of_monovary
  | exact _root_.doubly_stochastic_dotProduct_le_of_monovary (x := x) (y := y) (P := P) (hxy := hxy) (hP := hP)
  | solve | apply _root_.doubly_stochastic_dotProduct_le_of_monovary <;> assumption
  | solve | symm; apply _root_.doubly_stochastic_dotProduct_le_of_monovary <;> assumption

#print axioms recovered_7
alias «doubly_stochastic_dotProduct_le_of_monovary» := recovered_7

lemma recovered_8 (x y : Fin n → ℝ)
    (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (hxy : Monovary x y)
    (hEq : dotProduct x (((∑ σ, w σ • σ.permMatrix ℝ : Mₙ) : Mₙ) *ᵥ y) = dotProduct x y) :
    ∀ σ, 0 < w σ → Monovary x (y ∘ σ) := by
  first
  | exact _root_.fan_equality_implies_positive_weight_perm_monovary
  | exact _root_.fan_equality_implies_positive_weight_perm_monovary (x := x) (y := y) (w := w) (hw_nonneg := hw_nonneg) (hw_sum := hw_sum) (hxy := hxy) (hEq := hEq)
  | solve | apply _root_.fan_equality_implies_positive_weight_perm_monovary <;> assumption
  | solve | symm; apply _root_.fan_equality_implies_positive_weight_perm_monovary <;> assumption

#print axioms recovered_8
alias «fan_equality_implies_positive_weight_perm_monovary» := recovered_8

lemma recovered_9
    {x y : Fin n → ℝ} (hy : Antitone y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) {i j : Fin n}
    (hi : σ i ≤ m) (hj : ⟨m.1 + 1, hm⟩ ≤ σ j) :
    x i ≥ x j := by
  first
  | exact _root_.positive_weight_perm_preserves_strict_y_cuts
  | exact _root_.positive_weight_perm_preserves_strict_y_cuts (x := x) (y := y) (hy := hy) (σ := σ) (hmono := hmono) (m := m) (hm := hm) (hgap := hgap) (i := i) (j := j) (hi := hi) (hj := hj)
  | solve | apply _root_.positive_weight_perm_preserves_strict_y_cuts <;> assumption
  | solve | symm; apply _root_.positive_weight_perm_preserves_strict_y_cuts <;> assumption

#print axioms recovered_9
alias «positive_weight_perm_preserves_strict_y_cuts» := recovered_9

lemma recovered_10
    {x y : Fin n → ℝ} (hy : Antitone y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) :
    Monovary x (fun i => if σ i ≤ m then (1 : ℝ) else 0) := by
  first
  | exact _root_.strict_y_cut_indicator_monovary
  | exact _root_.strict_y_cut_indicator_monovary (x := x) (y := y) (hy := hy) (σ := σ) (hmono := hmono) (m := m) (hm := hm) (hgap := hgap)
  | solve | apply _root_.strict_y_cut_indicator_monovary <;> assumption
  | solve | symm; apply _root_.strict_y_cut_indicator_monovary <;> assumption

#print axioms recovered_10
alias «strict_y_cut_indicator_monovary» := recovered_10

lemma recovered_11
    {x y : Fin n → ℝ} (hy : Antitone y) (hxy : Monovary x y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) :
    ∑ i, x i * (if σ i ≤ m then (1 : ℝ) else 0) =
      dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0) := by
  first
  | exact _root_.strict_y_cut_indicator_dotProduct_eq
  | exact _root_.strict_y_cut_indicator_dotProduct_eq (x := x) (y := y) (hy := hy) (hxy := hxy) (σ := σ) (hmono := hmono) (m := m) (hm := hm) (hgap := hgap)
  | solve | apply _root_.strict_y_cut_indicator_dotProduct_eq <;> assumption
  | solve | symm; apply _root_.strict_y_cut_indicator_dotProduct_eq <;> assumption

#print axioms recovered_11
alias «strict_y_cut_indicator_dotProduct_eq» := recovered_11

lemma recovered_12
    {x y : Fin n → ℝ} (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ σ, 0 ≤ w σ)
    (hw_sum : ∑ σ, w σ = 1) (hxy : Monovary x y)
    (hPermMonovary : ∀ σ, 0 < w σ → Monovary x (y ∘ σ))
    (hy : Antitone y) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) :
    dotProduct x
        (((∑ σ, w σ • σ.permMatrix ℝ : Mₙ) : Mₙ) *ᵥ
          (fun i => if i ≤ m then (1 : ℝ) else 0)) =
      dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0) := by
  first
  | exact _root_.strict_y_cut_prefix_indicator_equality
  | exact _root_.strict_y_cut_prefix_indicator_equality (x := x) (y := y) (w := w) (hw_nonneg := hw_nonneg) (hw_sum := hw_sum) (hxy := hxy) (hPermMonovary := hPermMonovary) (hy := hy) (m := m) (hm := hm) (hgap := hgap)
  | solve | apply _root_.strict_y_cut_prefix_indicator_equality <;> assumption
  | solve | symm; apply _root_.strict_y_cut_prefix_indicator_equality <;> assumption

#print axioms recovered_12
alias «strict_y_cut_prefix_indicator_equality» := recovered_12

lemma recovered_13
    {X Y : Mₙ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (w : Equiv.Perm (Fin n) → ℝ) (σ₀ : Equiv.Perm (Fin n))
    (hX_reindex : hX.eigenvalues = ordered_hermitian_eigenvalues X hX ∘ σ₀)
    (hY_reindex : hY.eigenvalues = ordered_hermitian_eigenvalues Y hY ∘ σ₀)
    (hPermMonovary : ∀ σ, 0 < w σ → Monovary hX.eigenvalues (hY.eigenvalues ∘ σ)) :
    ∀ π, 0 < w (σ₀.symm.permCongr π) →
      Monovary (ordered_hermitian_eigenvalues X hX) (ordered_hermitian_eigenvalues Y hY ∘ π) := by
  intro π hπ
  let xOrd := ordered_hermitian_eigenvalues X hX
  let yOrd := ordered_hermitian_eigenvalues Y hY
  have hraw : Monovary hX.eigenvalues (hY.eigenvalues ∘ (σ₀.symm.permCongr π)) :=
    hPermMonovary (σ₀.symm.permCongr π) hπ
  have hraw' : Monovary (xOrd ∘ σ₀) ((yOrd ∘ σ₀) ∘ (σ₀.symm.permCongr π)) := by
                                                                                     
    simpa [xOrd, yOrd, hX_reindex, hY_reindex, Function.comp_assoc] using hraw
                                                                                                
  intro i j hij
  have hij' :
      ((yOrd ∘ σ₀) ∘ (σ₀.symm.permCongr π)) (σ₀.symm i) <
        ((yOrd ∘ σ₀) ∘ (σ₀.symm.permCongr π)) (σ₀.symm j) := by
    simpa [Function.comp_assoc] using hij
  have hle := hraw' hij'
  simpa [Function.comp_assoc] using hle
#print axioms recovered_13
alias «fan_equality_implies_positive_weight_perm_monovary_ordered» := recovered_13

lemma recovered_14 (r : Fin n) :
    (Finset.univ.filter fun i : Fin n => i ≤ r).card = r.1 + 1 := by
  have h := Fin.card_filter_val_lt (n := n) (m := r.1 + 1)
  have h' : (Finset.univ.filter fun i : Fin n => i ≤ r).card = min n (r.1 + 1) := by
    simpa only [Fin.le_iff_val_le_val, Nat.lt_succ_iff] using h
  have hr : r.1 + 1 ≤ n := Nat.succ_le_of_lt r.2
  omega
#print axioms recovered_14
alias «fin_prefix_card» := recovered_14

lemma recovered_15 (π : Equiv.Perm (Fin n)) (m : Fin n) :
    (Finset.univ.filter fun i : Fin n => π i ≤ m).card = m.1 + 1 := by
  first
  | exact _root_.perm_prefix_preimage_card
  | exact _root_.perm_prefix_preimage_card (π := π) (m := m)
  | solve | apply _root_.perm_prefix_preimage_card <;> assumption
  | solve | symm; apply _root_.perm_prefix_preimage_card <;> assumption

#print axioms recovered_15
alias «perm_prefix_preimage_card» := recovered_15

lemma recovered_16
    {x : Fin n → ℝ} (hx : Antitone x)
    (r : Fin n) (hr : (r : ℕ) + 1 < n)
    (hgap : x r > x ⟨r.1 + 1, hr⟩) {i j : Fin n}
    (hi : i ≤ r) (hj : r < j) :
    x i > x j := by
  first
  | exact _root_.antitone_strict_cut_separates
  | exact _root_.antitone_strict_cut_separates (x := x) (hx := hx) (r := r) (hr := hr) (hgap := hgap) (i := i) (j := j) (hi := hi) (hj := hj)
  | solve | apply _root_.antitone_strict_cut_separates <;> assumption
  | solve | symm; apply _root_.antitone_strict_cut_separates <;> assumption

#print axioms recovered_16
alias «antitone_strict_cut_separates» := recovered_16

lemma recovered_17
    {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    {π : Equiv.Perm (Fin n)} (hmono : Monovary x (y ∘ π))
    (m : Fin n) (hm : (m : ℕ) + 1 < n) (hgap_y : y m > y ⟨m.1 + 1, hm⟩)
    (r : Fin n) (hr : (r : ℕ) + 1 < n) (hgap_x : x r > x ⟨r.1 + 1, hr⟩) :
    ((m ≤ r → ∀ ⦃i : Fin n⦄, r < i → ¬ π i ≤ m) ∧
      (r < m → ∀ ⦃i : Fin n⦄, i ≤ r → ¬ m < π i)) := by
  exact _root_.ordered_positive_weight_perm_cut_support (x := x) (y := y) (π := π) hx hy hmono m hm hgap_y r hr hgap_x

#print axioms recovered_17
alias «ordered_positive_weight_perm_cut_support» := recovered_17

lemma recovered_18
    {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ π, 0 ≤ w π)
    (hPermMonovary : ∀ π, 0 < w π → Monovary x (y ∘ π))
    (m : Fin n) (hm : (m : ℕ) + 1 < n) (hgap_y : y m > y ⟨m.1 + 1, hm⟩)
    (r : Fin n) (hr : (r : ℕ) + 1 < n) (hgap_x : x r > x ⟨r.1 + 1, hr⟩) :
    ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
        (((∑ π, w π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0) ∧
      (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
        (((∑ π, w π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0)) := by
  exact _root_.ordered_strict_cut_birkhoff_zero_pattern (x := x) (y := y) hx hy w hw_nonneg hPermMonovary m hm hgap_y r hr hgap_x

#print axioms recovered_18
alias «ordered_strict_cut_birkhoff_zero_pattern» := recovered_18

lemma recovered_19
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (w : Equiv.Perm (Fin n) → ℝ) (σ₀ : Equiv.Perm (Fin n))
    (hwP : ((∑ σ, w σ • σ.permMatrix ℝ : Mₙ) : Mₙ) = fun i j : Fin n => (Q i j)^2) :
    let wOrd : Equiv.Perm (Fin n) → ℝ := fun π ↦ w (σ₀.symm.permCongr π)
    let QOrd : Mₙ := fun i j ↦ Q (σ₀.symm i) (σ₀.symm j)
    ((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) = fun i j => (QOrd i j)^2 := by
  first
  | exact _root_.ordered_birkhoff_matrix_eq_orthostochastic_conjugate
  | exact _root_.ordered_birkhoff_matrix_eq_orthostochastic_conjugate (Q := Q) (w := w) (σ₀ := σ₀) (hwP := hwP)
  | solve | apply _root_.ordered_birkhoff_matrix_eq_orthostochastic_conjugate <;> assumption
  | solve | symm; apply _root_.ordered_birkhoff_matrix_eq_orthostochastic_conjugate <;> assumption

#print axioms recovered_19
alias «ordered_birkhoff_matrix_eq_orthostochastic_conjugate» := recovered_19

lemma recovered_20
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (σ₀ : Equiv.Perm (Fin n)) :
    let QOrd : Mₙ := Matrix.reindex σ₀ σ₀ (Q : Mₙ)
    QOrd * QOrdᵀ = 1 := by
  first
  | exact _root_.ordered_relative_orthogonal_left
  | exact _root_.ordered_relative_orthogonal_left (Q := Q) (σ₀ := σ₀)
  | solve | apply _root_.ordered_relative_orthogonal_left <;> assumption
  | solve | symm; apply _root_.ordered_relative_orthogonal_left <;> assumption

#print axioms recovered_20
alias «ordered_relative_orthogonal_left» := recovered_20

lemma recovered_21
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (σ₀ : Equiv.Perm (Fin n)) :
    let QOrd : Mₙ := Matrix.reindex σ₀ σ₀ (Q : Mₙ)
    QOrdᵀ * QOrd = 1 := by
  first
  | exact _root_.ordered_relative_orthogonal_right
  | exact _root_.ordered_relative_orthogonal_right (Q := Q) (σ₀ := σ₀)
  | solve | apply _root_.ordered_relative_orthogonal_right <;> assumption
  | solve | symm; apply _root_.ordered_relative_orthogonal_right <;> assumption

#print axioms recovered_21
alias «ordered_relative_orthogonal_right» := recovered_21

lemma recovered_22
    (wOrd : Equiv.Perm (Fin n) → ℝ) (QOrd : Mₙ)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) = fun i j => (QOrd i j) ^ 2)
    {i j : Fin n}
    (hzero : (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0) :
    QOrd i j = 0 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_orthostochastic_entry_eq_zero_of_zero_pattern")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_orthostochastic_entry_eq_zero_of_zero_pattern") (wOrd := wOrd) (QOrd := QOrd) (hPOrd := hPOrd) (i := i) (j := j) (hzero := hzero)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_orthostochastic_entry_eq_zero_of_zero_pattern") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_orthostochastic_entry_eq_zero_of_zero_pattern") <;> assumption

#print axioms recovered_22
alias «ordered_orthostochastic_entry_eq_zero_of_zero_pattern» := recovered_22

lemma recovered_23
    (QOrd : Mₙ) (hQOrd_left : QOrd * QOrdᵀ = 1) {i j : Fin n} (hij : i ≠ j) :
    ∑ k, QOrd i k * QOrd j k = 0 := by
  first
  | exact _root_.ordered_relative_row_inner_eq_zero
  | exact _root_.ordered_relative_row_inner_eq_zero (QOrd := QOrd) (hQOrd_left := hQOrd_left) (i := i) (j := j) (hij := hij)
  | solve | apply _root_.ordered_relative_row_inner_eq_zero <;> assumption
  | solve | symm; apply _root_.ordered_relative_row_inner_eq_zero <;> assumption

#print axioms recovered_23
alias «ordered_relative_row_inner_eq_zero» := recovered_23

lemma recovered_24 (x : Fin n → ℝ) (A : Mₙ) :
    Commute (diagonal x) A ↔ ∀ i j, x i ≠ x j → A i j = 0 := by
  first
  | exact _root_.diagonal_commute_iff_off_block_zero
  | exact _root_.diagonal_commute_iff_off_block_zero (x := x) (A := A)
  | solve | apply _root_.diagonal_commute_iff_off_block_zero <;> assumption
  | solve | symm; apply _root_.diagonal_commute_iff_off_block_zero <;> assumption

#print axioms recovered_24
alias «diagonal_commute_iff_off_block_zero» := recovered_24

lemma recovered_25
    (QOrd : Mₙ) (m i j : Fin n) :
    ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) =
      ∑ k, (if k ≤ m then (1 : ℝ) else 0) * QOrd i k * QOrd j k := by
  first
  | exact _root_.ordered_prefix_projector_entry
  | exact _root_.ordered_prefix_projector_entry (QOrd := QOrd) (m := m) (i := i) (j := j)
  | solve | apply _root_.ordered_prefix_projector_entry <;> assumption
  | solve | symm; apply _root_.ordered_prefix_projector_entry <;> assumption

#print axioms recovered_25
alias «ordered_prefix_projector_entry» := recovered_25

lemma recovered_26
    {x : Fin n → ℝ} (hx : Antitone x) {i j : Fin n} (hij : i < j) (hneq : x i ≠ x j) :
    ∃ r : Fin n, ∃ hr : (r : ℕ) + 1 < n, i ≤ r ∧ r < j ∧ x r > x ⟨r.1 + 1, hr⟩ := by
  first
  | exact _root_.antitone_distinct_values_have_strict_cut_between
  | exact _root_.antitone_distinct_values_have_strict_cut_between (x := x) (hx := hx) (i := i) (j := j) (hij := hij) (hneq := hneq)
  | solve | apply _root_.antitone_distinct_values_have_strict_cut_between <;> assumption
  | solve | symm; apply _root_.antitone_distinct_values_have_strict_cut_between <;> assumption

#print axioms recovered_26
alias «antitone_distinct_values_have_strict_cut_between» := recovered_26

lemma recovered_27
    (QOrd : Mₙ) (m i j : Fin n) :
    ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) =
      ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) j i) := by
  first
  | exact _root_.ordered_prefix_projector_entry_symm
  | exact _root_.ordered_prefix_projector_entry_symm (QOrd := QOrd) (m := m) (i := i) (j := j)
  | solve | apply _root_.ordered_prefix_projector_entry_symm <;> assumption
  | solve | symm; apply _root_.ordered_prefix_projector_entry_symm <;> assumption

#print axioms recovered_27
alias «ordered_prefix_projector_entry_symm» := recovered_27

lemma recovered_28
    (wOrd : Equiv.Perm (Fin n) → ℝ) (xOrd yOrd : Fin n → ℝ)
    (hZeroPatternOrd :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0)))
    (QOrd : Mₙ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) = fun i j => (QOrd i j) ^ 2)
    (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩)
    (hgapX : xOrd r > xOrd ⟨r.1 + 1, hr⟩) :
    ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
        ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) = 0) ∧
      (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → r < j →
        ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) = 0)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut") (wOrd := wOrd) (xOrd := xOrd) (yOrd := yOrd) (hZeroPatternOrd := hZeroPatternOrd) (QOrd := QOrd) (hQOrd_left := hQOrd_left) (hPOrd := hPOrd) (m := m) (r := r) (hm := hm) (hr := hr) (hgapY := hgapY) (hgapX := hgapX)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut") <;> assumption

#print axioms recovered_28
alias «ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut» := recovered_28

lemma recovered_29
    (wOrd : Equiv.Perm (Fin n) → ℝ) (xOrd yOrd : Fin n → ℝ)
    (hxOrd : Antitone xOrd)
    (hZeroPatternOrd :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0)))
    (QOrd : Mₙ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) = fun i j => (QOrd i j) ^ 2)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    ∀ i j, xOrd i ≠ xOrd j →
      ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) = 0 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_zero_pattern_to_prefix_projector_off_block_zero")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_zero_pattern_to_prefix_projector_off_block_zero") (wOrd := wOrd) (xOrd := xOrd) (yOrd := yOrd) (hxOrd := hxOrd) (hZeroPatternOrd := hZeroPatternOrd) (QOrd := QOrd) (hQOrd_left := hQOrd_left) (hPOrd := hPOrd) (m := m) (hm := hm) (hgapY := hgapY)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_zero_pattern_to_prefix_projector_off_block_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_zero_pattern_to_prefix_projector_off_block_zero") <;> assumption

#print axioms recovered_29
alias «ordered_zero_pattern_to_prefix_projector_off_block_zero» := recovered_29

lemma recovered_30
    (wOrd : Equiv.Perm (Fin n) → ℝ) (xOrd yOrd : Fin n → ℝ)
    (hxOrd : Antitone xOrd)
    (hZeroPatternOrd :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0)))
    (QOrd : Mₙ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) = fun i j => (QOrd i j) ^ 2)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    Commute (diagonal xOrd)
      (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_prefix_projector_commutes_with_diagonal")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_prefix_projector_commutes_with_diagonal") (wOrd := wOrd) (xOrd := xOrd) (yOrd := yOrd) (hxOrd := hxOrd) (hZeroPatternOrd := hZeroPatternOrd) (QOrd := QOrd) (hQOrd_left := hQOrd_left) (hPOrd := hPOrd) (m := m) (hm := hm) (hgapY := hgapY)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_prefix_projector_commutes_with_diagonal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_prefix_projector_commutes_with_diagonal") <;> assumption

#print axioms recovered_30
alias «ordered_prefix_projector_commutes_with_diagonal» := recovered_30

lemma recovered_31
    (wOrd : Equiv.Perm (Fin n) → ℝ) (xOrd yOrd : Fin n → ℝ)
    (QOrd : Mₙ)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) = fun i j => (QOrd i j) ^ 2)
    (hIndicatorEqOrd :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct xOrd
              (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) *ᵥ
                (fun i => if i ≤ m then (1 : ℝ) else 0)) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0))
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    trace (diagonal xOrd *
        (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) =
      dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_prefix_projector_trace_eq_prefix_sum")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_prefix_projector_trace_eq_prefix_sum") (wOrd := wOrd) (xOrd := xOrd) (yOrd := yOrd) (QOrd := QOrd) (hPOrd := hPOrd) (hIndicatorEqOrd := hIndicatorEqOrd) (m := m) (hm := hm) (hgapY := hgapY)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_prefix_projector_trace_eq_prefix_sum") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_prefix_projector_trace_eq_prefix_sum") <;> assumption

#print axioms recovered_31
alias «ordered_prefix_projector_trace_eq_prefix_sum» := recovered_31

lemma recovered_32
    (xOrd yOrd : Fin n → ℝ) (QOrd : Mₙ)
    (hyOrd_antitone : Antitone yOrd)
    (hQOrd_right : QOrdᵀ * QOrd = 1)
    (hPrefixCommute :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          Commute (diagonal xOrd)
            (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) :
    Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_conjugate_commutes_with_ordered_y_diagonal")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_conjugate_commutes_with_ordered_y_diagonal") (xOrd := xOrd) (yOrd := yOrd) (QOrd := QOrd) (hyOrd_antitone := hyOrd_antitone) (hQOrd_right := hQOrd_right) (hPrefixCommute := hPrefixCommute)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_conjugate_commutes_with_ordered_y_diagonal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_conjugate_commutes_with_ordered_y_diagonal") <;> assumption

#print axioms recovered_32
alias «ordered_conjugate_commutes_with_ordered_y_diagonal» := recovered_32

lemma recovered_33
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C D : E →ₗ[ℝ] E} (hC : C.IsSymmetric) (hCD : Commute C D) (μ : ℝ) :
    let hInv : ∀ v ∈ Module.End.eigenspace D μ, C v ∈ Module.End.eigenspace D μ :=
      fun _ hv => Module.End.mapsTo_genEigenspace_of_comm hCD.symm μ 1 hv
    (C.restrict hInv).IsSymmetric := by
  first
  | exact _root_.symmetric_restrict_eigenspace_of_commute
  | exact _root_.symmetric_restrict_eigenspace_of_commute (E := E) (C := C) (D := D) (hC := hC) (hCD := hCD) (μ := μ)
  | solve | apply _root_.symmetric_restrict_eigenspace_of_commute <;> assumption
  | solve | symm; apply _root_.symmetric_restrict_eigenspace_of_commute <;> assumption

#print axioms recovered_33
alias «symmetric_restrict_eigenspace_of_commute» := recovered_33

lemma recovered_34
    (A B : Mₙ) (hAB : Commute A B) :
    Commute (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) := by
  first
  | exact _root_.matrix_toEuclideanLin_commute_of_commute
  | exact _root_.matrix_toEuclideanLin_commute_of_commute (A := A) (B := B) (hAB := hAB)
  | solve | apply _root_.matrix_toEuclideanLin_commute_of_commute <;> assumption
  | solve | symm; apply _root_.matrix_toEuclideanLin_commute_of_commute <;> assumption

#print axioms recovered_34
alias «matrix_toEuclideanLin_commute_of_commute» := recovered_34

lemma recovered_35 (y : Fin n → ℝ) :
    (Matrix.toEuclideanLin (diagonal y : Mₙ)).IsSymmetric := by
  first
  | exact _root_.diagonal_toEuclideanLin_isSymmetric
  | exact _root_.diagonal_toEuclideanLin_isSymmetric (y := y)
  | solve | apply _root_.diagonal_toEuclideanLin_isSymmetric <;> assumption
  | solve | symm; apply _root_.diagonal_toEuclideanLin_isSymmetric <;> assumption

#print axioms recovered_35
alias «diagonal_toEuclideanLin_isSymmetric» := recovered_35

lemma recovered_36 (xOrd : Fin n → ℝ) (QOrd : Mₙ) :
    (Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Mₙ)).IsSymmetric := by
  first
  | exact _root_.conjugate_diagonal_toEuclideanLin_isSymmetric
  | exact _root_.conjugate_diagonal_toEuclideanLin_isSymmetric (xOrd := xOrd) (QOrd := QOrd)
  | solve | apply _root_.conjugate_diagonal_toEuclideanLin_isSymmetric <;> assumption
  | solve | symm; apply _root_.conjugate_diagonal_toEuclideanLin_isSymmetric <;> assumption

#print axioms recovered_36
alias «conjugate_diagonal_toEuclideanLin_isSymmetric» := recovered_36

lemma recovered_37
    (xOrd yOrd : Fin n → ℝ) (QOrd : Mₙ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)) (μ : ℝ) :
    let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Mₙ)
    let D := Matrix.toEuclideanLin (diagonal yOrd : Mₙ)
    let hInv : ∀ v ∈ Module.End.eigenspace D μ, C v ∈ Module.End.eigenspace D μ :=
      fun _ hv => Module.End.mapsTo_genEigenspace_of_comm
        (matrix_toEuclideanLin_commute_of_commute _ _ hComm).symm μ 1 hv
    (C.restrict hInv).IsSymmetric := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Spectrum.0.ordered_y_block_restriction_symmetric")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Spectrum.0.ordered_y_block_restriction_symmetric") (xOrd := xOrd) (yOrd := yOrd) (QOrd := QOrd) (hComm := hComm) (μ := μ)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Spectrum.0.ordered_y_block_restriction_symmetric") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Spectrum.0.ordered_y_block_restriction_symmetric") <;> assumption

#print axioms recovered_37
alias «ordered_y_block_restriction_symmetric» := recovered_37

lemma recovered_38
    (xOrd yOrd : Fin n → ℝ) (QOrd : Mₙ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)) :
    let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Mₙ)
    let D := Matrix.toEuclideanLin (diagonal yOrd : Mₙ)
    ∃ (b : OrthonormalBasis
        ((μ : Module.End.Eigenvalues D) ×
          Fin (Module.finrank ℝ (Module.End.eigenspace D μ)))
        ℝ (EuclideanSpace ℝ (Fin n)))
      (z : ((μ : Module.End.Eigenvalues D) ×
          Fin (Module.finrank ℝ (Module.End.eigenspace D μ))) → ℝ),
      (∀ a, D (b a) = ((a.1 : Module.End.Eigenvalues D) : ℝ) • b a) ∧
      ∀ a, C (b a) = z a • b a := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Spectrum.0.ordered_y_block_collected_simultaneous_basis")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Spectrum.0.ordered_y_block_collected_simultaneous_basis") (xOrd := xOrd) (yOrd := yOrd) (QOrd := QOrd) (hComm := hComm)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Spectrum.0.ordered_y_block_collected_simultaneous_basis") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Spectrum.0.ordered_y_block_collected_simultaneous_basis") <;> assumption

#print axioms recovered_38
alias «ordered_y_block_collected_simultaneous_basis» := recovered_38

lemma recovered_39
    (xOrd yOrd : Fin n → ℝ) (QOrd : Mₙ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)) :
    let C : Mₙ := QOrdᵀ * diagonal xOrd * QOrd
    ∀ i j : Fin n, yOrd i ≠ yOrd j → C i j = 0 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_conjugate_off_block_zero_of_y_distinct")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_conjugate_off_block_zero_of_y_distinct") (xOrd := xOrd) (yOrd := yOrd) (QOrd := QOrd) (hComm := hComm)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_conjugate_off_block_zero_of_y_distinct") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_conjugate_off_block_zero_of_y_distinct") <;> assumption

#print axioms recovered_39
alias «ordered_conjugate_off_block_zero_of_y_distinct» := recovered_39

lemma recovered_40
    (xOrd yOrd : Fin n → ℝ) (QOrd : Mₙ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)) :
    let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Mₙ)
    let D := Matrix.toEuclideanLin (diagonal yOrd : Mₙ)
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (z : Fin n → ℝ) (μidx : Fin n → Module.End.Eigenvalues D),
      (∀ i, D (b i) = ((μidx i : Module.End.Eigenvalues D) : ℝ) • b i) ∧
      ∀ i, C (b i) = z i • b i := by
  first
  | exact _root_.ordered_y_block_common_eigenbasis_fin
  | exact _root_.ordered_y_block_common_eigenbasis_fin (xOrd := xOrd) (yOrd := yOrd) (QOrd := QOrd) (hComm := hComm)
  | solve | apply _root_.ordered_y_block_common_eigenbasis_fin <;> assumption
  | solve | symm; apply _root_.ordered_y_block_common_eigenbasis_fin <;> assumption

#print axioms recovered_40
alias «ordered_y_block_common_eigenbasis_fin» := recovered_40

lemma recovered_41
    (x : Fin n → ℝ) (Q : Mₙ) (hQ : Q * Qᵀ = 1) :
    (Qᵀ * diagonal x * Q : Mₙ).charpoly = (diagonal x : Mₙ).charpoly := by
  first
  | exact _root_.orthogonal_conjugate_diagonal_charpoly_eq
  | exact _root_.orthogonal_conjugate_diagonal_charpoly_eq (x := x) (Q := Q) (hQ := hQ)
  | solve | apply _root_.orthogonal_conjugate_diagonal_charpoly_eq <;> assumption
  | solve | symm; apply _root_.orthogonal_conjugate_diagonal_charpoly_eq <;> assumption

#print axioms recovered_41
alias «orthogonal_conjugate_diagonal_charpoly_eq» := recovered_41

lemma recovered_42
    (xOrd z : Fin n → ℝ) (QOrd : Mₙ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiag : (QOrdᵀ * diagonal xOrd * QOrd : Mₙ) =
      (S : Mₙ) * diagonal z * ((S : Mₙ)ᵀ)) :
    Multiset.map z Finset.univ.val = Multiset.map xOrd Finset.univ.val := by
  first
  | exact _root_.ordered_simultaneous_diagonal_multiset_eq
  | exact _root_.ordered_simultaneous_diagonal_multiset_eq (xOrd := xOrd) (z := z) (QOrd := QOrd) (hQOrd_left := hQOrd_left) (S := S) (hDiag := hDiag)
  | solve | apply _root_.ordered_simultaneous_diagonal_multiset_eq <;> assumption
  | solve | symm; apply _root_.ordered_simultaneous_diagonal_multiset_eq <;> assumption

#print axioms recovered_42
alias «ordered_simultaneous_diagonal_multiset_eq» := recovered_42

lemma recovered_43
    (A B : Mₙ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ : Fin n → ℝ)
    (hA : ∀ i, Matrix.toEuclideanLin A (b i) = z i • b i)
    (hB : ∀ i, Matrix.toEuclideanLin B (b i) = μ i • b i) :
    ∃ S : Matrix.orthogonalGroup (Fin n) ℝ,
      A = (S : Mₙ) * diagonal z * ((S : Mₙ)ᵀ) ∧
      B = (S : Mₙ) * diagonal μ * ((S : Mₙ)ᵀ) := by
  first
  | exact _root_.common_eigenbasis_orthogonal_diagonalization
  | exact _root_.common_eigenbasis_orthogonal_diagonalization (A := A) (B := B) (b := b) (z := z) (μ := μ) (hA := hA) (hB := hB)
  | solve | apply _root_.common_eigenbasis_orthogonal_diagonalization <;> assumption
  | solve | symm; apply _root_.common_eigenbasis_orthogonal_diagonalization <;> assumption

#print axioms recovered_43
alias «common_eigenbasis_orthogonal_diagonalization» := recovered_43

lemma recovered_44
    (A B : Mₙ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ : Fin n → ℝ)
    (hA : ∀ i, Matrix.toEuclideanLin A (b i) = z i • b i)
    (hB : ∀ i, Matrix.toEuclideanLin B (b i) = μ i • b i) :
    trace (A * B) = dotProduct z μ := by
  first
  | exact _root_.common_eigenbasis_trace_eq_dotProduct
  | exact _root_.common_eigenbasis_trace_eq_dotProduct (A := A) (B := B) (b := b) (z := z) (μ := μ) (hA := hA) (hB := hB)
  | solve | apply _root_.common_eigenbasis_trace_eq_dotProduct <;> assumption
  | solve | symm; apply _root_.common_eigenbasis_trace_eq_dotProduct <;> assumption

#print axioms recovered_44
alias «common_eigenbasis_trace_eq_dotProduct» := recovered_44

lemma recovered_45
    (yOrd μ : Fin n → ℝ)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiagD : (diagonal yOrd : Mₙ) = (S : Mₙ) * diagonal μ * ((S : Mₙ)ᵀ)) :
    ∀ i j : Fin n, yOrd i ≠ μ j → (S : Mₙ) i j = 0 := by
  first
  | exact _root_.ordered_common_diagonalizer_column_support_on_y_fiber
  | exact _root_.ordered_common_diagonalizer_column_support_on_y_fiber (yOrd := yOrd) (μ := μ) (S := S) (hDiagD := hDiagD)
  | solve | apply _root_.ordered_common_diagonalizer_column_support_on_y_fiber <;> assumption
  | solve | symm; apply _root_.ordered_common_diagonalizer_column_support_on_y_fiber <;> assumption

#print axioms recovered_45
alias «ordered_common_diagonalizer_column_support_on_y_fiber» := recovered_45

lemma recovered_46
    {α : Type*} [LinearOrder α]
    {f g : Fin n → α}
    (hf : Antitone f) (hg : Antitone g)
    (hfg : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  first
  | exact _root_.antitone_eq_of_multiset_eq
  | exact _root_.antitone_eq_of_multiset_eq (α := α) (f := f) (g := g) (hf := hf) (hg := hg) (hfg := hfg)
  | solve | apply _root_.antitone_eq_of_multiset_eq <;> assumption
  | solve | symm; apply _root_.antitone_eq_of_multiset_eq <;> assumption

#print axioms recovered_46
alias «antitone_eq_of_multiset_eq» := recovered_46

lemma recovered_47
    {α : Type*} [LinearOrder α]
    {f g : Fin n → α}
    (hg : Antitone g)
    (hfg : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f ∘ Tuple.sort (OrderDual.toDual ∘ f) = g := by
  first
  | exact _root_.sort_toDual_eq_of_antitone_multiset_eq
  | exact _root_.sort_toDual_eq_of_antitone_multiset_eq (α := α) (f := f) (g := g) (hg := hg) (hfg := hfg)
  | solve | apply _root_.sort_toDual_eq_of_antitone_multiset_eq <;> assumption
  | solve | symm; apply _root_.sort_toDual_eq_of_antitone_multiset_eq <;> assumption

#print axioms recovered_47
alias «sort_toDual_eq_of_antitone_multiset_eq» := recovered_47

lemma recovered_48
    {α : Type*} (f : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    Multiset.map (f ∘ σ) Finset.univ.val = Multiset.map f Finset.univ.val := by
  first
  | exact _root_.multiset_map_comp_perm
  | exact _root_.multiset_map_comp_perm (α := α) (f := f) (σ := σ)
  | solve | apply _root_.multiset_map_comp_perm <;> assumption
  | solve | symm; apply _root_.multiset_map_comp_perm <;> assumption

#print axioms recovered_48
alias «multiset_map_comp_perm» := recovered_48

lemma recovered_49
    (C D : Mₙ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ yOrd : Fin n → ℝ)
    (hyOrd_antitone : Antitone yOrd)
    (hDb : ∀ i, Matrix.toEuclideanLin D (b i) = μ i • b i)
    (hCb : ∀ i, Matrix.toEuclideanLin C (b i) = z i • b i)
    (hμMultiset : Multiset.map μ Finset.univ.val = Multiset.map yOrd Finset.univ.val) :
    ∃ (SOrd : Matrix.orthogonalGroup (Fin n) ℝ) (zOrd : Fin n → ℝ),
      C = (SOrd : Mₙ) * diagonal zOrd * ((SOrd : Mₙ)ᵀ) ∧
      D = (SOrd : Mₙ) * diagonal yOrd * ((SOrd : Mₙ)ᵀ) ∧
      Multiset.map zOrd Finset.univ.val = Multiset.map z Finset.univ.val ∧
      ∀ ⦃i j : Fin n⦄, i ≤ j → yOrd i = yOrd j → zOrd i ≥ zOrd j := by
  first
  | exact _root_.ordered_reindexed_common_diagonalization
  | exact _root_.ordered_reindexed_common_diagonalization (C := C) (D := D) (b := b) (z := z) (μ := μ) (yOrd := yOrd) (hyOrd_antitone := hyOrd_antitone) (hDb := hDb) (hCb := hCb) (hμMultiset := hμMultiset)
  | solve | apply _root_.ordered_reindexed_common_diagonalization <;> assumption
  | solve | symm; apply _root_.ordered_reindexed_common_diagonalization <;> assumption

#print axioms recovered_49
alias «ordered_reindexed_common_diagonalization» := recovered_49

lemma recovered_50 (m : Fin n) :
    Antitone (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) := by
  first
  | exact _root_.prefix_indicator_antitone
  | exact _root_.prefix_indicator_antitone (m := m)
  | solve | apply _root_.prefix_indicator_antitone <;> assumption
  | solve | symm; apply _root_.prefix_indicator_antitone <;> assumption

#print axioms recovered_50
alias «prefix_indicator_antitone» := recovered_50

lemma recovered_51
    (yOrd : Fin n → ℝ) (A : Mₙ)
    (hyOrd_antitone : Antitone yOrd)
    (hSupport : ∀ i j : Fin n, yOrd i ≠ yOrd j → A i j = 0)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    Commute (diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)) A := by
  first
  | exact _root_.strict_cut_prefix_projector_commutes_with_supported_matrix
  | exact _root_.strict_cut_prefix_projector_commutes_with_supported_matrix (yOrd := yOrd) (A := A) (hyOrd_antitone := hyOrd_antitone) (hSupport := hSupport) (m := m) (hm := hm) (hgapY := hgapY)
  | solve | apply _root_.strict_cut_prefix_projector_commutes_with_supported_matrix <;> assumption
  | solve | symm; apply _root_.strict_cut_prefix_projector_commutes_with_supported_matrix <;> assumption

#print axioms recovered_51
alias «strict_cut_prefix_projector_commutes_with_supported_matrix» := recovered_51

lemma recovered_52
    (C : Mₙ) (zOrd yOrd : Fin n → ℝ)
    (SOrd : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiagCOrd : C = (SOrd : Mₙ) * diagonal zOrd * ((SOrd : Mₙ)ᵀ))
    (hyOrd_antitone : Antitone yOrd)
    (hSupportOrd : ∀ i j : Fin n, yOrd i ≠ yOrd j → (SOrd : Mₙ) i j = 0)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)) =
      dotProduct zOrd (fun i => if i ≤ m then (1 : ℝ) else 0) := by
  first
  | exact _root_.ordered_reindexed_common_diagonalizer_prefix_trace
  | exact _root_.ordered_reindexed_common_diagonalizer_prefix_trace (C := C) (zOrd := zOrd) (yOrd := yOrd) (SOrd := SOrd) (hDiagCOrd := hDiagCOrd) (hyOrd_antitone := hyOrd_antitone) (hSupportOrd := hSupportOrd) (m := m) (hm := hm) (hgapY := hgapY)
  | solve | apply _root_.ordered_reindexed_common_diagonalizer_prefix_trace <;> assumption
  | solve | symm; apply _root_.ordered_reindexed_common_diagonalizer_prefix_trace <;> assumption

#print axioms recovered_52
alias «ordered_reindexed_common_diagonalizer_prefix_trace» := recovered_52

lemma recovered_53
    (x z : Fin n → ℝ)
    (hx : Antitone x)
    (hzx : Multiset.map z Finset.univ.val = Multiset.map x Finset.univ.val)
    (m : Fin n)
    (hPrefixEq :
      dotProduct z (fun i => if i ≤ m then (1 : ℝ) else 0) =
        dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0)) :
    ∀ ⦃i j : Fin n⦄, i ≤ m → m < j → z i ≥ z j := by
  first
  | exact _root_.prefix_sum_eq_of_antitone_multiset_eq_forces_no_cross_inversion
  | exact _root_.prefix_sum_eq_of_antitone_multiset_eq_forces_no_cross_inversion (x := x) (z := z) (hx := hx) (hzx := hzx) (m := m) (hPrefixEq := hPrefixEq)
  | solve | apply _root_.prefix_sum_eq_of_antitone_multiset_eq_forces_no_cross_inversion <;> assumption
  | solve | symm; apply _root_.prefix_sum_eq_of_antitone_multiset_eq_forces_no_cross_inversion <;> assumption

#print axioms recovered_53
alias «prefix_sum_eq_of_antitone_multiset_eq_forces_no_cross_inversion» := recovered_53

lemma recovered_54
    (y z : Fin n → ℝ)
    (hy : Antitone y)
    (hBlock : ∀ ⦃i j : Fin n⦄, i ≤ j → y i = y j → z i ≥ z j)
    (hCut :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        y m > y ⟨m.1 + 1, hm⟩ →
          ∀ ⦃i j : Fin n⦄, i ≤ m → m < j → z i ≥ z j) :
    Antitone z := by
  first
  | exact _root_.blockwise_and_strict_cut_antitone_implies_antitone
  | exact _root_.blockwise_and_strict_cut_antitone_implies_antitone (y := y) (z := z) (hy := hy) (hBlock := hBlock) (hCut := hCut)
  | solve | apply _root_.blockwise_and_strict_cut_antitone_implies_antitone <;> assumption
  | solve | symm; apply _root_.blockwise_and_strict_cut_antitone_implies_antitone <;> assumption

#print axioms recovered_54
alias «blockwise_and_strict_cut_antitone_implies_antitone» := recovered_54

lemma recovered_55
    (xOrd yOrd zOrd : Fin n → ℝ)
    (hxOrd_antitone : Antitone xOrd)
    (hyOrd_antitone : Antitone yOrd)
    (hZOrdMultiset : Multiset.map zOrd Finset.univ.val = Multiset.map xOrd Finset.univ.val)
    (hBlockAntitone : ∀ ⦃i j : Fin n⦄, i ≤ j → yOrd i = yOrd j → zOrd i ≥ zOrd j)
    (hPrefixEq :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct zOrd (fun i => if i ≤ m then (1 : ℝ) else 0) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0)) :
    zOrd = xOrd := by
  first
  | exact _root_.ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces
  | exact _root_.ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces (xOrd := xOrd) (yOrd := yOrd) (zOrd := zOrd) (hxOrd_antitone := hxOrd_antitone) (hyOrd_antitone := hyOrd_antitone) (hZOrdMultiset := hZOrdMultiset) (hBlockAntitone := hBlockAntitone) (hPrefixEq := hPrefixEq)
  | solve | apply _root_.ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces <;> assumption
  | solve | symm; apply _root_.ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces <;> assumption

#print axioms recovered_55
alias «ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces» := recovered_55

lemma recovered_56
    (σ : Equiv.Perm (Fin n)) (A : Mₙ) :
    (σ.permMatrix ℝ) * Matrix.reindex σ σ A * ((σ.permMatrix ℝ)ᵀ) = A := by
  first
  | exact _root_.permMatrix_conj_reindex
  | exact _root_.permMatrix_conj_reindex (σ := σ) (A := A)
  | solve | apply _root_.permMatrix_conj_reindex <;> assumption
  | solve | symm; apply _root_.permMatrix_conj_reindex <;> assumption

#print axioms recovered_56
alias «permMatrix_conj_reindex» := recovered_56

lemma recovered_57
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (σ.permMatrix ℝ) * diagonal x * ((σ.permMatrix ℝ)ᵀ) = diagonal (x ∘ σ) := by
  first
  | exact _root_.permMatrix_conj_diagonal
  | exact _root_.permMatrix_conj_diagonal (σ := σ) (x := x)
  | solve | apply _root_.permMatrix_conj_diagonal <;> assumption
  | solve | symm; apply _root_.permMatrix_conj_diagonal <;> assumption

#print axioms recovered_57
alias «permMatrix_conj_diagonal» := recovered_57

private lemma recovered_58
    (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix ℝ : Mₙ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  first
  | exact _root_.permMatrix_mem_orthogonalGroup
  | exact _root_.permMatrix_mem_orthogonalGroup (σ := σ)
  | solve | apply _root_.permMatrix_mem_orthogonalGroup <;> assumption
  | solve | symm; apply _root_.permMatrix_mem_orthogonalGroup <;> assumption

#print axioms recovered_58
alias «permMatrix_mem_orthogonalGroup» := recovered_58

lemma recovered_59
    (X Y : 𝕊)
    (hX : (X : Mₙ).IsHermitian) (hY : (Y : Mₙ).IsHermitian)
    (U W Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ : (Q : Mₙ) = (U : Mₙ)ᵀ * (W : Mₙ))
    (hdiagX : (X : Mₙ) = (U : Mₙ) * diagonal hX.eigenvalues * (U : Mₙ)ᵀ)
    (hdiagY : (Y : Mₙ) = (W : Mₙ) * diagonal hY.eigenvalues * (W : Mₙ)ᵀ)
    (σ₀ : Equiv.Perm (Fin n))
    (xOrd yOrd : Fin n → ℝ)
    (hX_reindex : hX.eigenvalues = xOrd ∘ σ₀)
    (hY_reindex : hY.eigenvalues = yOrd ∘ σ₀)
    (QOrd : Mₙ)
    (hQOrd_def : QOrd = Matrix.reindex σ₀ σ₀ (Q : Mₙ))
    (SOrd : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiagCOrd : (QOrdᵀ * diagonal xOrd * QOrd : Mₙ) =
      (SOrd : Mₙ) * diagonal xOrd * ((SOrd : Mₙ)ᵀ))
    (hDiagDOrd : (diagonal yOrd : Mₙ) =
      (SOrd : Mₙ) * diagonal yOrd * ((SOrd : Mₙ)ᵀ)) :
    ∃ V : orthogonalGroup (Fin n) ℝ,
      (X : Mₙ) = (V : Mₙ) * diagonal hX.eigenvalues * (V : Mₙ)ᵀ ∧
        (Y : Mₙ) = (V : Mₙ) * diagonal hY.eigenvalues * (V : Mₙ)ᵀ := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_transport_common_diagonalization_to_theorem_coordinates")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_transport_common_diagonalization_to_theorem_coordinates") (X := X) (Y := Y) (hX := hX) (hY := hY) (U := U) (W := W) (Q := Q) (hQ := hQ) (hdiagX := hdiagX) (hdiagY := hdiagY) (σ₀ := σ₀) (xOrd := xOrd) (yOrd := yOrd) (hX_reindex := hX_reindex) (hY_reindex := hY_reindex) (QOrd := QOrd) (hQOrd_def := hQOrd_def) (SOrd := SOrd) (hDiagCOrd := hDiagCOrd) (hDiagDOrd := hDiagDOrd)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_transport_common_diagonalization_to_theorem_coordinates") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.ordered_transport_common_diagonalization_to_theorem_coordinates") <;> assumption

#print axioms recovered_59
alias «ordered_transport_common_diagonalization_to_theorem_coordinates» := recovered_59

lemma recovered_60
    (X Y : 𝕊)
    (hX : (X : Mₙ).IsHermitian) (hY : (Y : Mₙ).IsHermitian)
    (U W : Matrix.orthogonalGroup (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ : (Q : Mₙ) = (U : Mₙ)ᵀ * (W : Mₙ))
    (hdiagX : (X : Mₙ) = (U : Mₙ) * diagonal hX.eigenvalues * (U : Mₙ)ᵀ)
    (hdiagY : (Y : Mₙ) = (W : Mₙ) * diagonal hY.eigenvalues * (W : Mₙ)ᵀ)
    (σ₀ : Equiv.Perm (Fin n))
    (hσ₀ : ∀ {A : Mₙ} (hA : A.IsHermitian),
      hA.eigenvalues = ordered_hermitian_eigenvalues A hA ∘ σ₀)
    (wOrd : Equiv.Perm (Fin n) → ℝ)
    (xOrd : Fin n → ℝ) (yOrd : Fin n → ℝ)
    (hX_reindex : hX.eigenvalues = xOrd ∘ σ₀)
    (hY_reindex : hY.eigenvalues = yOrd ∘ σ₀)
    (hxOrd_antitone : Antitone xOrd)
    (hyOrd_antitone : Antitone yOrd)
    (hIndicatorEqOrd :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct xOrd
              (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) *ᵥ
                (fun i => if i ≤ m then (1 : ℝ) else 0)) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0))
    (hZeroPatternOrd :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                (((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) i j) = 0)))
    (QOrd : Mₙ)
    (hQOrd_def : QOrd = Matrix.reindex σ₀ σ₀ (Q : Mₙ))
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (hQOrd_right : QOrdᵀ * QOrd = 1)
    (hPOrd :
      ((∑ π, wOrd π • π.permMatrix ℝ : Mₙ) : Mₙ) = fun i j => (QOrd i j) ^ 2) :
    ∃ V : orthogonalGroup (Fin n) ℝ,
      (X : Mₙ) = (V : Mₙ) * diagonal hX.eigenvalues * (V : Mₙ)ᵀ ∧
        (Y : Mₙ) = (V : Mₙ) * diagonal hY.eigenvalues * (V : Mₙ)ᵀ := by
                                                                                                  
                                                                                             
                                                                                                 
                                                                   
  have hPrefixCut :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j)
                  = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → r < j →
                ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j)
                  = 0)) := by
    intro m r hm hr hgapY hgapX
                                                                                              
    exact ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut
      wOrd xOrd yOrd hZeroPatternOrd QOrd hQOrd_left hPOrd m r hm hr hgapY hgapX
  have hPrefixCommute :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          Commute (diagonal xOrd)
            (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) := by
    intro m hm hgapY
                                                                                       
                                                               
    exact ordered_prefix_projector_commutes_with_diagonal
      wOrd xOrd yOrd hxOrd_antitone hZeroPatternOrd QOrd hQOrd_left hPOrd m hm hgapY
  have hPrefixTrace :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          trace (diagonal xOrd *
            (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0) := by
    intro m hm hgapY
                                                                                            
                                
    exact ordered_prefix_projector_trace_eq_prefix_sum
      wOrd xOrd yOrd QOrd hPOrd hIndicatorEqOrd m hm hgapY
  have hOrderedConjugateCommute :
      Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd) := by
                                                                                            
                               
    exact ordered_conjugate_commutes_with_ordered_y_diagonal
      xOrd yOrd QOrd hyOrd_antitone hQOrd_right hPrefixCommute
  have hOrderedOffBlockZero :
      ∀ i j : Fin n, yOrd i ≠ yOrd j → (QOrdᵀ * diagonal xOrd * QOrd : Mₙ) i j = 0 := by
                                                                                          
    exact ordered_conjugate_off_block_zero_of_y_distinct
      xOrd yOrd QOrd hOrderedConjugateCommute
  have hOrderedBlockRestrictSymm :
      ∀ μ : ℝ,
        let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Mₙ)
        let D := Matrix.toEuclideanLin (diagonal yOrd : Mₙ)
        let hInv : ∀ v ∈ Module.End.eigenspace D μ, C v ∈ Module.End.eigenspace D μ :=
          fun _ hv => Module.End.mapsTo_genEigenspace_of_comm
            (matrix_toEuclideanLin_commute_of_commute _ _ hOrderedConjugateCommute).symm μ 1 hv
        (C.restrict hInv).IsSymmetric := by
    intro μ
                                                                                              
                                                                                       
    exact ordered_y_block_restriction_symmetric xOrd yOrd QOrd hOrderedConjugateCommute μ
  have hCollectedBasis :
      let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Mₙ)
      let D := Matrix.toEuclideanLin (diagonal yOrd : Mₙ)
      ∃ (b : OrthonormalBasis
          ((μ : Module.End.Eigenvalues D) ×
            Fin (Module.finrank ℝ (Module.End.eigenspace D μ)))
          ℝ (EuclideanSpace ℝ (Fin n)))
        (z : ((μ : Module.End.Eigenvalues D) ×
            Fin (Module.finrank ℝ (Module.End.eigenspace D μ))) → ℝ),
        (∀ a, D (b a) = ((a.1 : Module.End.Eigenvalues D) : ℝ) • b a) ∧
        ∀ a, C (b a) = z a • b a := by
                                                                                          
                                                               
    exact ordered_y_block_collected_simultaneous_basis xOrd yOrd QOrd hOrderedConjugateCommute
  have hFiniteCommonBasis :
      let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Mₙ)
      let D := Matrix.toEuclideanLin (diagonal yOrd : Mₙ)
      ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
        (z : Fin n → ℝ) (μidx : Fin n → Module.End.Eigenvalues D),
        (∀ i, D (b i) = ((μidx i : Module.End.Eigenvalues D) : ℝ) • b i) ∧
        ∀ i, C (b i) = z i • b i := by
                                                                                             
                                    
    exact ordered_y_block_common_eigenbasis_fin xOrd yOrd QOrd hOrderedConjugateCommute
  let C : Mₙ := QOrdᵀ * diagonal xOrd * QOrd
  let D : Mₙ := diagonal yOrd
  rcases hFiniteCommonBasis with ⟨b, z, μidx, hDb, hCb⟩
  let μ : Fin n → ℝ := fun i ↦ ((μidx i : Module.End.Eigenvalues (Matrix.toEuclideanLin D)) : ℝ)
  obtain ⟨S, hDiagC, hDiagD⟩ :=
    common_eigenbasis_orthogonal_diagonalization C D b z μ
      (by
        intro i
                                                                                
        simpa [C] using hCb i)
      (by
        intro i
                                                                                               
        simpa [D, μ] using hDb i)
  have hZMultiset : Multiset.map z Finset.univ.val = Multiset.map xOrd Finset.univ.val := by
                                                                                              
    simpa [C] using
      ordered_simultaneous_diagonal_multiset_eq xOrd z QOrd hQOrd_left S hDiagC
  have hμMultiset : Multiset.map μ Finset.univ.val = Multiset.map yOrd Finset.univ.val := by
    have hDiagD' : (((1 : Mₙ)ᵀ) * diagonal yOrd * (1 : Mₙ) : Mₙ) =
        (S : Mₙ) * diagonal μ * ((S : Mₙ)ᵀ) := by
      simpa [D] using hDiagD
                                                                                                  
    simpa [μ] using
      ordered_simultaneous_diagonal_multiset_eq yOrd μ (1 : Mₙ) (by simp) S hDiagD'
  have hColumnSupport :
      ∀ i j : Fin n, yOrd i ≠ μ j → (S : Mₙ) i j = 0 := by
                                                                                                
                                                
    simpa [D] using
      ordered_common_diagonalizer_column_support_on_y_fiber yOrd μ S hDiagD
  let τμ : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ μ)
  have hμ_sorted : μ ∘ τμ = yOrd := by
                                                                                           
                                                                              
    exact sort_toDual_eq_of_antitone_multiset_eq hyOrd_antitone hμMultiset
  have hTraceCommon : trace (C * D) = dotProduct z μ := by
                                                                                                  
    exact common_eigenbasis_trace_eq_dotProduct C D b z μ
      (by
        intro i
        simpa [C] using hCb i)
      (by
        intro i
        simpa [D, μ] using hDb i)
  obtain ⟨SOrd, zOrd, hDiagCOrd, hDiagDOrd, hZOrdMultiset, hBlockAntitone⟩ :=
    ordered_reindexed_common_diagonalization C D b z μ yOrd hyOrd_antitone
      (by
        intro i
        simpa [D, μ] using hDb i)
      (by
        intro i
        simpa [C] using hCb i)
      hμMultiset
  have hSupportOrd :
      ∀ i j : Fin n, yOrd i ≠ yOrd j → (SOrd : Mₙ) i j = 0 := by
                                                                                                
    simpa using ordered_common_diagonalizer_column_support_on_y_fiber yOrd yOrd SOrd hDiagDOrd
  have hZOrdMultisetX :
      Multiset.map zOrd Finset.univ.val = Multiset.map xOrd Finset.univ.val :=
    hZOrdMultiset.trans hZMultiset
                                                                                                
                                                                              
  let _ := hQ
  let _ := hPrefixCut
  let _ := hPrefixCommute
  let _ := hPrefixTrace
  let _ := hOrderedConjugateCommute
  let _ := hOrderedOffBlockZero
  let _ := hOrderedBlockRestrictSymm
  let _ := hCollectedBasis
  let _ := hDiagC
  let _ := hDiagD
  let _ := hZMultiset
  let _ := hμMultiset
  let _ := hColumnSupport
  let _ := hTraceCommon
  let _ := SOrd
  let _ := zOrd
  let _ := hDiagCOrd
  let _ := hDiagDOrd
  let _ := hZOrdMultiset
  let _ := hBlockAntitone
  let _ := hSupportOrd
  let _ := hyOrd_antitone
  let _ := hQOrd_right
  have hPrefixTraceOrd :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct zOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) =
            dotProduct xOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) := by
    intro m hm hgapY
                                                                                                
                                                                    
    calc
      dotProduct zOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)
        = trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)) := by
            symm
            exact ordered_reindexed_common_diagonalizer_prefix_trace
              C zOrd yOrd SOrd hDiagCOrd hyOrd_antitone hSupportOrd m hm hgapY
      _ = dotProduct xOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) := by
            calc
              trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0))
                = trace (diagonal xOrd *
                    (QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) := by
                      calc
                        trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0))
                          = trace ((QOrdᵀ * diagonal xOrd) *
                              (QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0))) := by
                                  simp [C, Matrix.mul_assoc]
                        _ = trace ((QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) *
                              QOrdᵀ) * diagonal xOrd) := by
                                  simpa [Matrix.mul_assoc] using
                                    (Matrix.trace_mul_cycle QOrdᵀ (diagonal xOrd)
                                      (QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)))
                        _ = trace (diagonal xOrd *
                              (QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) := by
                                  rw [Matrix.trace_mul_comm]
              _ = dotProduct xOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) :=
                    hPrefixTrace m hm hgapY
  have hzx : zOrd = xOrd :=
    ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces
      xOrd yOrd zOrd hxOrd_antitone hyOrd_antitone hZOrdMultisetX hBlockAntitone hPrefixTraceOrd
  have hDiagCOrdX :
      C = (SOrd : Mₙ) * diagonal xOrd * ((SOrd : Mₙ)ᵀ) := by
                                                                                         
    simpa [hzx] using hDiagCOrd
                                                                                                  
                                                                                                   
  exact ordered_transport_common_diagonalization_to_theorem_coordinates
    X Y hX hY U W Q hQ hdiagX hdiagY σ₀ xOrd yOrd hX_reindex hY_reindex
    QOrd hQOrd_def SOrd (by simpa [C] using hDiagCOrdX) hDiagDOrd
#print axioms recovered_60
alias «ordered_fan_equality_common_diagonalization» := recovered_60

lemma recovered_61 (X Y : 𝕊)
    (h : ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
      (X : Mₙ) = (V : Mₙ) * diagonal X.property.isHermitian.eigenvalues * (V : Mₙ)ᵀ ∧
        (Y : Mₙ) = (V : Mₙ) * diagonal Y.property.isHermitian.eigenvalues * (V : Mₙ)ᵀ) :
    trace ((X : Mₙ) * (Y : Mₙ)) =
      dotProduct X.property.isHermitian.eigenvalues Y.property.isHermitian.eigenvalues := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.common_orthogonal_diagonalization_implies_fan_equality")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.common_orthogonal_diagonalization_implies_fan_equality") (X := X) (Y := Y) (h := h)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.common_orthogonal_diagonalization_implies_fan_equality") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.Fan.0.common_orthogonal_diagonalization_implies_fan_equality") <;> assumption

#print axioms recovered_61
alias «common_orthogonal_diagonalization_implies_fan_equality» := recovered_61

theorem recovered_62 (X Y : 𝕊) :
    let hX := X.property.isHermitian
    let hY := Y.property.isHermitian
    trace ((X : Mₙ) * (Y : Mₙ)) ≤ dotProduct hX.eigenvalues hY.eigenvalues := by
  first
  | exact _root_.fan_inequality_trace_le_dotProduct_eigenvalues
  | exact _root_.fan_inequality_trace_le_dotProduct_eigenvalues (X := X) (Y := Y)
  | solve | apply _root_.fan_inequality_trace_le_dotProduct_eigenvalues <;> assumption
  | solve | symm; apply _root_.fan_inequality_trace_le_dotProduct_eigenvalues <;> assumption

#print axioms recovered_62
alias «fan_inequality_trace_le_dotProduct_eigenvalues» := recovered_62

theorem recovered_63 (X Y : 𝕊) :
    let hX := X.property.isHermitian
    let hY := Y.property.isHermitian
    trace ((X : Mₙ) * (Y : Mₙ)) = dotProduct hX.eigenvalues hY.eigenvalues ↔
      ∃ V : orthogonalGroup (Fin n) ℝ,
        (X : Mₙ) = (V : Mₙ) * diagonal hX.eigenvalues * (V : Mₙ)ᵀ ∧
          (Y : Mₙ) = (V : Mₙ) * diagonal hY.eigenvalues * (V : Mₙ)ᵀ := by
  first
  | exact _root_.fan_inequality_trace_eq_iff_exists_orthogonal_diagonalization
  | exact _root_.fan_inequality_trace_eq_iff_exists_orthogonal_diagonalization (X := X) (Y := Y)
  | solve | apply _root_.fan_inequality_trace_eq_iff_exists_orthogonal_diagonalization <;> assumption
  | solve | symm; apply _root_.fan_inequality_trace_eq_iff_exists_orthogonal_diagonalization <;> assumption

#print axioms recovered_63
alias «fan_inequality_trace_eq_iff_exists_orthogonal_diagonalization» := recovered_63
end


end


end Recovery_F_321c6bedf09baa2a4e6051ca
