import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_1
import ReasLib.Analysis.Optimization.PermutationSymmetry
import ReasLib.LinearAlgebra.Matrix.Permutation
import ReasLib.Order.Rearrangement
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ef109293bc2359ae1a6feae0




                                                                               

section

variable {n : ℕ}

                                                                                               
                                                                                               
                                                                 

theorem recovered_0 (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  first
  | exact _root_.permMatrix_mem_orthogonalGroup
  | exact _root_.permMatrix_mem_orthogonalGroup (σ := σ)
  | solve | apply _root_.permMatrix_mem_orthogonalGroup <;> assumption
  | solve | symm; apply _root_.permMatrix_mem_orthogonalGroup <;> assumption

#print axioms recovered_0

noncomputable def recovered_1 (σ : Equiv.Perm (Fin n)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨σ.permMatrix ℝ, permMatrix_mem_orthogonalGroup σ⟩

                                                                               

example : @recovered_1 = (by first | exact @_root_.permutationOrthogonalMatrix | (apply _root_.permutationOrthogonalMatrix <;> assumption) | (intros; apply _root_.permutationOrthogonalMatrix <;> assumption)) := rfl
#print axioms recovered_1

noncomputable def recovered_2 (n : ℕ) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Set.range permutationOrthogonalMatrix


example : @recovered_2 = (by first | exact @_root_.permutationOrthogonalFamily | (apply _root_.permutationOrthogonalFamily <;> assumption) | (intros; apply _root_.permutationOrthogonalFamily <;> assumption)) := rfl
#print axioms recovered_2

                                                                                               
                           

noncomputable def recovered_3 (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort x ∘ Fin.revPerm


                                                                                                 
                                                  

example : @recovered_3 = (by first | exact @_root_.descendingRearrangement | (apply _root_.descendingRearrangement <;> assumption) | (intros; apply _root_.descendingRearrangement <;> assumption)) := rfl
#print axioms recovered_3

abbrev recovered_4 (f : (Fin n → ℝ) → EReal) : Prop :=
  IsSymmetricFunction Λ[n] f

                                                                                               
                             

example : @recovered_4 = (by first | exact @_root_.IsPermutationSymmetricFunction | (apply _root_.IsPermutationSymmetricFunction <;> assumption) | (intros; apply _root_.IsPermutationSymmetricFunction <;> assumption)) := rfl
#print axioms recovered_4

lemma recovered_5
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permutationOrthogonalMatrix σ • x = x ∘ σ := by
  first
  | exact _root_.permutationOrthogonalMatrix_smul
  | exact _root_.permutationOrthogonalMatrix_smul (σ := σ) (x := x)
  | solve | apply _root_.permutationOrthogonalMatrix_smul <;> assumption
  | solve | symm; apply _root_.permutationOrthogonalMatrix_smul <;> assumption

#print axioms recovered_5

lemma recovered_6
    (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (x ∘ σ)↓ = x↓ := by
  first
  | exact _root_.descendingRearrangement_comp_perm
  | exact _root_.descendingRearrangement_comp_perm (x := x) (σ := σ)
  | solve | apply _root_.descendingRearrangement_comp_perm <;> assumption
  | solve | symm; apply _root_.descendingRearrangement_comp_perm <;> assumption

#print axioms recovered_6

lemma recovered_7
    (x : Fin n → ℝ) :
    permutationOrthogonalMatrix (Tuple.sort x * Fin.revPerm) • x = x↓ := by
  first
  | exact _root_.descendingRearrangement_eq_sort_perm_smul
  | exact _root_.descendingRearrangement_eq_sort_perm_smul (x := x)
  | solve | apply _root_.descendingRearrangement_eq_sort_perm_smul <;> assumption
  | solve | symm; apply _root_.descendingRearrangement_eq_sort_perm_smul <;> assumption

#print axioms recovered_7

theorem recovered_8
    (f : (Fin n → ℝ) → EReal) :
    IsPermutationSymmetricFunction f ↔
      IsProperExtendedRealFunction f ∧ ∀ x, f x = f x↓ := by
  first
  | exact _root_.isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement
  | exact _root_.isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement (f := f)
  | solve | apply _root_.isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement <;> assumption
  | solve | symm; apply _root_.isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement <;> assumption

#print axioms recovered_8
end



end Recovery_F_ef109293bc2359ae1a6feae0
