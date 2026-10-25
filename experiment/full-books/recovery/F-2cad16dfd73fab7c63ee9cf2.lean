import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_2
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_33
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_10
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
import ReasLib.Analysis.Matrix.DoublyStochastic
import ReasLib.Analysis.Matrix.Spectrum
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2cad16dfd73fab7c63ee9cf2








                                                                               

open Matrix
open InnerProductSpace
open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

local notation "Mₙ" => Matrix (Fin n) (Fin n) ℝ
local notation "𝕊" => symmetricMatrices n


local instance recovered_0 : NormedAddCommGroup Mₙ :=
  Matrix.frobeniusNormedAddCommGroup

#print axioms recovered_0

local instance recovered_1 : NormedSpace ℝ Mₙ :=
  Matrix.frobeniusNormedSpace

#print axioms recovered_1

local instance recovered_2 : InnerProductSpace ℝ Mₙ :=
  Matrix.frobeniusInnerProductSpace

                                                                                                
       

#print axioms recovered_2

lemma recovered_3 (A B : Mₙ) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  first
  | exact _root_.matrix_inner_eq_sum_mul
  | exact _root_.matrix_inner_eq_sum_mul (A := A) (B := B)
  | solve | apply _root_.matrix_inner_eq_sum_mul <;> assumption
  | solve | symm; apply _root_.matrix_inner_eq_sum_mul <;> assumption

#print axioms recovered_3

lemma recovered_4 (X Y : 𝕊) :
    (toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) X = Matrix.trace ((X : Mₙ) * (Y : Mₙ)) := by
  first
  | exact _root_.toDualMap_apply_eq_trace_mul
  | exact _root_.toDualMap_apply_eq_trace_mul (X := X) (Y := Y)
  | solve | apply _root_.toDualMap_apply_eq_trace_mul <;> assumption
  | solve | symm; apply _root_.toDualMap_apply_eq_trace_mul <;> assumption

#print axioms recovered_4

lemma recovered_5 (x : Fin n → ℝ) :
    Antitone (x↓) := by
  first
  | exact _root_.antitone_descendingRearrangement
  | exact _root_.antitone_descendingRearrangement (x := x)
  | solve | apply _root_.antitone_descendingRearrangement <;> assumption
  | solve | symm; apply _root_.antitone_descendingRearrangement <;> assumption

#print axioms recovered_5

lemma recovered_6 (x : Fin n → ℝ) :
    (x↓)↓ = x↓ := by
  first
  | exact _root_.descendingRearrangement_idem
  | exact _root_.descendingRearrangement_idem (x := x)
  | solve | apply _root_.descendingRearrangement_idem <;> assumption
  | solve | symm; apply _root_.descendingRearrangement_idem <;> assumption

#print axioms recovered_6

lemma recovered_7 (x : Fin n → ℝ) (hx : Antitone x) :
    x↓ = x := by
  first
  | exact _root_.descendingRearrangement_eq_self_of_antitone
  | exact _root_.descendingRearrangement_eq_self_of_antitone (x := x) (hx := hx)
  | solve | apply _root_.descendingRearrangement_eq_self_of_antitone <;> assumption
  | solve | symm; apply _root_.descendingRearrangement_eq_self_of_antitone <;> assumption

#print axioms recovered_7

lemma recovered_8
    (x y : Fin n → ℝ) (hy : Antitone y) :
    dotProduct x y ≤ dotProduct x↓ y := by
  first
  | exact _root_.dotProduct_le_dotProduct_descendingRearrangement
  | exact _root_.dotProduct_le_dotProduct_descendingRearrangement (x := x) (y := y) (hy := hy)
  | solve | apply _root_.dotProduct_le_dotProduct_descendingRearrangement <;> assumption
  | solve | symm; apply _root_.dotProduct_le_dotProduct_descendingRearrangement <;> assumption

#print axioms recovered_8

lemma recovered_9 (x : Fin n → ℝ) :
    Matrix.diagonal x ∈ 𝕊 := by
  first
  | exact _root_.diagonal_mem_symmetricMatrices
  | exact _root_.diagonal_mem_symmetricMatrices (x := x)
  | solve | apply _root_.diagonal_mem_symmetricMatrices <;> assumption
  | solve | symm; apply _root_.diagonal_mem_symmetricMatrices <;> assumption

#print axioms recovered_9
alias «diagonal_mem_symmetricMatrices» := recovered_9

lemma recovered_10
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    (U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ ∈ 𝕊 := by
  first
  | exact _root_.orthogonal_conjugate_diagonal_mem
  | exact _root_.orthogonal_conjugate_diagonal_mem (U := U) (x := x)
  | solve | apply _root_.orthogonal_conjugate_diagonal_mem <;> assumption
  | solve | symm; apply _root_.orthogonal_conjugate_diagonal_mem <;> assumption

#print axioms recovered_10

lemma recovered_11
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix.charpoly ((U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ) =
      Matrix.charpoly (Matrix.diagonal x) := by
  first
  | exact _root_.orthogonal_conjugate_diagonal_charpoly
  | exact _root_.orthogonal_conjugate_diagonal_charpoly (U := U) (x := x)
  | solve | apply _root_.orthogonal_conjugate_diagonal_charpoly <;> assumption
  | solve | symm; apply _root_.orthogonal_conjugate_diagonal_charpoly <;> assumption

#print axioms recovered_11

lemma recovered_12
    (x : Fin n → ℝ) (hx : Antitone x) :
    let A : Mₙ := Matrix.diagonal x
    let hA : A.IsHermitian := by simp [A]
    hA.eigenvalues₀ = fun j : Fin (Fintype.card (Fin n)) ↦ x (Fin.cast (by simp) j) := by
  first
  | exact _root_.diagonal_eigenvalues_zero_indexed_of_antitone
  | exact _root_.diagonal_eigenvalues_zero_indexed_of_antitone (x := x) (hx := hx)
  | solve | apply _root_.diagonal_eigenvalues_zero_indexed_of_antitone <;> assumption
  | solve | symm; apply _root_.diagonal_eigenvalues_zero_indexed_of_antitone <;> assumption

#print axioms recovered_12

lemma recovered_13
    (x : Fin n → ℝ) (hx : Antitone x) :
    symmetric_eigenvalue_function ⟨Matrix.diagonal x, diagonal_mem_symmetricMatrices x⟩ = x := by
  first
  | exact _root_.diagonal_symmetric_eigenvalue_function_eq_of_antitone
  | exact _root_.diagonal_symmetric_eigenvalue_function_eq_of_antitone (x := x) (hx := hx)
  | solve | apply _root_.diagonal_symmetric_eigenvalue_function_eq_of_antitone <;> assumption
  | solve | symm; apply _root_.diagonal_symmetric_eigenvalue_function_eq_of_antitone <;> assumption

#print axioms recovered_13

lemma recovered_14
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) (hx : Antitone x) :
    symmetric_eigenvalue_function
        ⟨(U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ,
          orthogonal_conjugate_diagonal_mem U x⟩ = x := by
  first
  | exact _root_.orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone
  | exact _root_.orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone (U := U) (x := x) (hx := hx)
  | solve | apply _root_.orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone <;> assumption
  | solve | symm; apply _root_.orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone <;> assumption

#print axioms recovered_14

private lemma recovered_15 {A B : Mₙ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Monovary hA.eigenvalues hB.eigenvalues := by
  first
  | exact _root_.hermitian_eigenvalues_monovary
  | exact _root_.hermitian_eigenvalues_monovary (A := A) (B := B) (hA := hA) (hB := hB)
  | solve | apply _root_.hermitian_eigenvalues_monovary <;> assumption
  | solve | symm; apply _root_.hermitian_eigenvalues_monovary <;> assumption

#print axioms recovered_15

private lemma recovered_16
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (fun i j : Fin n ↦ (Q i j)^2 : Mₙ) ∈ doublyStochastic ℝ (Fin n) := by
  first
  | exact _root_.orthogonal_entrywise_sq_mem_doubly_stochastic
  | exact _root_.orthogonal_entrywise_sq_mem_doubly_stochastic (Q := Q)
  | solve | apply _root_.orthogonal_entrywise_sq_mem_doubly_stochastic <;> assumption
  | solve | symm; apply _root_.orthogonal_entrywise_sq_mem_doubly_stochastic <;> assumption

#print axioms recovered_16

private lemma recovered_17 (y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    (((Q : Mₙ) * Matrix.diagonal y * ((Q : Mₙ)ᵀ)) i i) = ∑ j, (Q i j)^2 * y j := by
  first
  | exact _root_.diagonal_conj_entry
  | exact _root_.diagonal_conj_entry (y := y) (Q := Q) (i := i)
  | solve | apply _root_.diagonal_conj_entry <;> assumption
  | solve | symm; apply _root_.diagonal_conj_entry <;> assumption

#print axioms recovered_17

private lemma recovered_18 (x y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.trace (Matrix.diagonal x * (Q : Mₙ) * Matrix.diagonal y * ((Q : Mₙ)ᵀ)) =
      dotProduct x ((fun i j : Fin n ↦ (Q i j)^2 : Mₙ) *ᵥ y) := by
  first
  | exact _root_.orthogonal_trace_reduction
  | exact _root_.orthogonal_trace_reduction (x := x) (y := y) (Q := Q)
  | solve | apply _root_.orthogonal_trace_reduction <;> assumption
  | solve | symm; apply _root_.orthogonal_trace_reduction <;> assumption

#print axioms recovered_18

private lemma recovered_19 (x y : Fin n → ℝ) (P : Mₙ)
    (hxy : Monovary x y) (hP : P ∈ doublyStochastic ℝ (Fin n)) :
    dotProduct x (P *ᵥ y) ≤ dotProduct x y := by
  first
  | exact _root_.doubly_stochastic_dotProduct_le_of_monovary
  | exact _root_.doubly_stochastic_dotProduct_le_of_monovary (x := x) (y := y) (P := P) (hxy := hxy) (hP := hP)
  | solve | apply _root_.doubly_stochastic_dotProduct_le_of_monovary <;> assumption
  | solve | symm; apply _root_.doubly_stochastic_dotProduct_le_of_monovary <;> assumption

#print axioms recovered_19

lemma recovered_20 (Y : 𝕊) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (Y : Mₙ) = (U : Mₙ) * Matrix.diagonal Y.property.isHermitian.eigenvalues * (U : Mₙ)ᵀ := by
  first
  | exact _root_.exists_orthogonal_diagonalization_with_eigenvalues
  | exact _root_.exists_orthogonal_diagonalization_with_eigenvalues (Y := Y)
  | solve | apply _root_.exists_orthogonal_diagonalization_with_eigenvalues <;> assumption
  | solve | symm; apply _root_.exists_orthogonal_diagonalization_with_eigenvalues <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    ∃ σ : Equiv.Perm (Fin n), ∀ X : 𝕊,
      X.property.isHermitian.eigenvalues = symmetric_eigenvalue_function X ∘ σ := by
  first
  | exact _root_.exists_eigenvalue_reindex_perm
  | solve | apply _root_.exists_eigenvalue_reindex_perm <;> assumption
  | solve | symm; apply _root_.exists_eigenvalue_reindex_perm <;> assumption

#print axioms recovered_21

lemma recovered_22 (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    dotProduct (x ∘ σ) (y ∘ σ) = dotProduct x y := by
  first
  | exact _root_.dotProduct_comp_perm
  | exact _root_.dotProduct_comp_perm (σ := σ) (x := x) (y := y)
  | solve | apply _root_.dotProduct_comp_perm <;> assumption
  | solve | symm; apply _root_.dotProduct_comp_perm <;> assumption

#print axioms recovered_22

lemma recovered_23
    (X Y : 𝕊) :
    Matrix.trace ((X : Mₙ) * (Y : Mₙ)) ≤
      dotProduct (symmetric_eigenvalue_function X) (symmetric_eigenvalue_function Y) := by
  first
  | exact _root_.fan_inequality_trace_le_dotProduct_symmetric_eigenvalue_function
  | exact _root_.fan_inequality_trace_le_dotProduct_symmetric_eigenvalue_function (X := X) (Y := Y)
  | solve | apply _root_.fan_inequality_trace_le_dotProduct_symmetric_eigenvalue_function <;> assumption
  | solve | symm; apply _root_.fan_inequality_trace_le_dotProduct_symmetric_eigenvalue_function <;> assumption

#print axioms recovered_23

lemma recovered_24
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    Matrix.diagonal (x ∘ σ) =
      ((permutationOrthogonalMatrix σ : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ) *
        Matrix.diagonal x *
        (((permutationOrthogonalMatrix σ : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ)ᵀ) := by
  first
  | exact _root_.diagonal_comp_perm_eq_orthogonal_conjugate
  | exact _root_.diagonal_comp_perm_eq_orthogonal_conjugate (σ := σ) (x := x)
  | solve | apply _root_.diagonal_comp_perm_eq_orthogonal_conjugate <;> assumption
  | solve | symm; apply _root_.diagonal_comp_perm_eq_orthogonal_conjugate <;> assumption

#print axioms recovered_24

lemma recovered_25
    (Y : 𝕊) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (Y : Mₙ) = (U : Mₙ) * Matrix.diagonal (symmetric_eigenvalue_function Y) * (U : Mₙ)ᵀ := by
  first
  | exact _root_.exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function
  | exact _root_.exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function (Y := Y)
  | solve | apply _root_.exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function <;> assumption
  | solve | symm; apply _root_.exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function <;> assumption

#print axioms recovered_25

lemma recovered_26
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (Y : 𝕊)
    (hY : (Y : Mₙ) = (U : Mₙ) * Matrix.diagonal (symmetric_eigenvalue_function Y) * (U : Mₙ)ᵀ)
    (x : Fin n → ℝ) :
    Matrix.trace (((U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ) * (Y : Mₙ)) =
      dotProduct x (symmetric_eigenvalue_function Y) := by
  first
  | exact _root_.trace_diagonal_mul_eq_dotProduct
  | exact _root_.trace_diagonal_mul_eq_dotProduct (U := U) (Y := Y) (hY := hY) (x := x)
  | solve | apply _root_.trace_diagonal_mul_eq_dotProduct <;> assumption
  | solve | symm; apply _root_.trace_diagonal_mul_eq_dotProduct <;> assumption

#print axioms recovered_26

theorem recovered_27
    (f : (Fin n → ℝ) → EReal) (hf : IsPermutationSymmetricFunction f) :
    (fun Y : 𝕊 ↦ conjugate_function (f ∘ symmetric_eigenvalue_function) ↑(toDualMap ℝ 𝕊 Y)) =
      fun Y : 𝕊 ↦ conjugate_function f (dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) := by
  first
  | exact _root_.spectral_conjugate_formula
  | exact _root_.spectral_conjugate_formula (f := f) (hf := hf)
  | solve | apply _root_.spectral_conjugate_formula <;> assumption
  | solve | symm; apply _root_.spectral_conjugate_formula <;> assumption

#print axioms recovered_27
end


end


end Recovery_F_2cad16dfd73fab7c63ee9cf2
