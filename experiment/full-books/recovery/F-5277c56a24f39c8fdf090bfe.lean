import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_7
import ReasLib.LinearAlgebra.Matrix.Permutation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5277c56a24f39c8fdf090bfe

open _root_.Matrix


                                                                               

namespace Matrix

section

variable {n : ℕ}

                                                                                                 
                                                                   

abbrev IsGeneralizedPermutation := @_root_.Matrix.IsGeneralizedPermutation

def recovered_1 : IsGeneralizedPermutation (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine
    { entry_eq_zero_or_one_or_neg_one := ?_
      row_existsUnique_ne_zero := ?_
      col_existsUnique_ne_zero := ?_ }
  · intro i j
                                                                                
    by_cases hij : i = j
    · right
      left
      subst j
      simp
    · left
      simp [hij]
  · intro i
                                                                         
    refine ⟨i, ?_, ?_⟩
    · simp
    · intro j hj
      by_contra hji
      have hij : ¬i = j := by
        simpa [eq_comm] using hji
      exact hj (by simp [hij])
  · intro j
                                                                            
    refine ⟨j, ?_, ?_⟩
    · simp
    · intro i hi
      by_contra hij
      exact hi (by simp [hij])


#print axioms recovered_1
example : @recovered_1 = @_root_.Matrix.IsGeneralizedPermutation.one_instance := rfl
end

end Matrix

section

variable {n : ℕ}

                                                                                     
                                                                    

def recovered_2 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | Matrix.IsGeneralizedPermutation A}

                                                                                            
                                                                         
                                                                                                 
                                     

example : @recovered_2 = (by first | exact @_root_.generalizedPermutationMatrices | (apply _root_.generalizedPermutationMatrices <;> assumption) | (intros; apply _root_.generalizedPermutationMatrices <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 (n : ℕ) :
    generalizedPermutationMatrices n = {A | Matrix.IsGeneralizedPermutation A} := by
  first
  | exact _root_.generalizedPermutationMatrices_def
  | exact _root_.generalizedPermutationMatrices_def (n := n)
  | solve | apply _root_.generalizedPermutationMatrices_def <;> assumption
  | solve | symm; apply _root_.generalizedPermutationMatrices_def <;> assumption

#print axioms recovered_3

                                                         
                                                                                         
                                                    
                                                                         

@[simp] theorem recovered_4 :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ generalizedPermutationMatrices n := by
  first
  | exact _root_.one_mem_generalizedPermutationMatrices
  | solve | apply _root_.one_mem_generalizedPermutationMatrices <;> assumption
  | solve | symm; apply _root_.one_mem_generalizedPermutationMatrices <;> assumption

#print axioms recovered_4

theorem recovered_5 (n : ℕ) :
    Set.Nonempty (generalizedPermutationMatrices n) := by
  first
  | exact _root_.generalizedPermutationMatrices_nonempty
  | exact _root_.generalizedPermutationMatrices_nonempty (n := n)
  | solve | apply _root_.generalizedPermutationMatrices_nonempty <;> assumption
  | solve | symm; apply _root_.generalizedPermutationMatrices_nonempty <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ Λᴳ[n] ↔ Matrix.IsGeneralizedPermutation A := by
  first
  | exact _root_.mem_generalizedPermutationMatrices_iff
  | exact _root_.mem_generalizedPermutationMatrices_iff (A := A)
  | solve | apply _root_.mem_generalizedPermutationMatrices_iff <;> assumption
  | solve | symm; apply _root_.mem_generalizedPermutationMatrices_iff <;> assumption

#print axioms recovered_6
end



end Recovery_F_5277c56a24f39c8fdf090bfe
