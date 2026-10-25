import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_6
import ReasLib.LinearAlgebra.Matrix.Permutation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_912d437e1219dcf2dd6797ce



                                                                               

section

variable {n : ℕ}

                                                                                                
                                                                                          
                                                    

def recovered_0 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Set.range fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ

                                                                                          
                                 
                                                                                               
                                

example : @recovered_0 = (by first | exact @_root_.Matrix.permutationMatrices | (apply _root_.Matrix.permutationMatrices <;> assumption) | (intros; apply _root_.Matrix.permutationMatrices <;> assumption)) := rfl
#print axioms recovered_0
abbrev permutationMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Set.range fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ

                                                                                          
                                 
                                                                                               
                                

@[simp] theorem recovered_1 (n : ℕ) :
    permutationMatrices n = Set.range (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ) := by
                                                                           
  rfl
#print axioms recovered_1
alias «permutationMatrices_def» := recovered_1

@[simp] theorem recovered_2 (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ permutationMatrices n := by
                                                                                
  rw [permutationMatrices_def]
  exact Set.mem_range_self σ
#print axioms recovered_2
alias «permMatrix_mem_permutationMatrices» := recovered_2

theorem recovered_3 (n : ℕ) : Set.Nonempty (permutationMatrices n) := by
                                                                       
  refine ⟨(1 : Equiv.Perm (Fin n)).permMatrix ℝ, ?_⟩
  exact permMatrix_mem_permutationMatrices (n := n) (1 : Equiv.Perm (Fin n))
#print axioms recovered_3
alias «permutationMatrices_nonempty» := recovered_3

@[simp] theorem recovered_4 (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ permutationMatrices n ↔ ∃ σ : Equiv.Perm (Fin n), A = σ.permMatrix ℝ := by
                                                                                  
  constructor
  · intro hA
    rw [permutationMatrices_def] at hA
    rcases hA with ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact permMatrix_mem_permutationMatrices σ
#print axioms recovered_4
alias «mem_permutationMatrices_iff» := recovered_4
end



end Recovery_F_912d437e1219dcf2dd6797ce
