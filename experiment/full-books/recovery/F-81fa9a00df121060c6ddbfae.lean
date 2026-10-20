import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_31
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
import ReasLib.Analysis.Matrix.PosDef
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_81fa9a00df121060c6ddbfae



                                                                               

section

                                                                                            
                                  

def recovered_0 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosSemidef

                                                                                           
                              

example : @recovered_0 = (by first | exact @_root_.positiveSemidefiniteMatrices | (apply _root_.positiveSemidefiniteMatrices <;> assumption) | (intros; apply _root_.positiveSemidefiniteMatrices <;> assumption)) := rfl
#print axioms recovered_0

def recovered_1 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosDef

                                                                                            
                                  

example : @recovered_1 = (by first | exact @_root_.positiveDefiniteMatrices | (apply _root_.positiveDefiniteMatrices <;> assumption) | (intros; apply _root_.positiveDefiniteMatrices <;> assumption)) := rfl
#print axioms recovered_1

def recovered_2 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  fun A ↦ (-A).PosSemidef

                                                                                           
                              

example : @recovered_2 = (by first | exact @_root_.negativeSemidefiniteMatrices | (apply _root_.negativeSemidefiniteMatrices <;> assumption) | (intros; apply _root_.negativeSemidefiniteMatrices <;> assumption)) := rfl
#print axioms recovered_2

def recovered_3 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  fun A ↦ (-A).PosDef

                                                                                 

example : @recovered_3 = (by first | exact @_root_.negativeDefiniteMatrices | (apply _root_.negativeDefiniteMatrices <;> assumption) | (intros; apply _root_.negativeDefiniteMatrices <;> assumption)) := rfl
#print axioms recovered_3

theorem recovered_4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveSemidefiniteMatrices n ↔ A.PosSemidef := by
  first
  | exact _root_.mem_positiveSemidefiniteMatrices_iff
  | exact _root_.mem_positiveSemidefiniteMatrices_iff (n := n) (A := A)
  | solve | apply _root_.mem_positiveSemidefiniteMatrices_iff <;> assumption
  | solve | symm; apply _root_.mem_positiveSemidefiniteMatrices_iff <;> assumption

#print axioms recovered_4

theorem recovered_5 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveDefiniteMatrices n ↔ A.PosDef := by
  first
  | exact _root_.mem_positiveDefiniteMatrices_iff
  | exact _root_.mem_positiveDefiniteMatrices_iff (n := n) (A := A)
  | solve | apply _root_.mem_positiveDefiniteMatrices_iff <;> assumption
  | solve | symm; apply _root_.mem_positiveDefiniteMatrices_iff <;> assumption

#print axioms recovered_5

theorem recovered_6 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ negativeSemidefiniteMatrices n ↔ (-A).PosSemidef := by
  first
  | exact _root_.mem_negativeSemidefiniteMatrices_iff
  | exact _root_.mem_negativeSemidefiniteMatrices_iff (n := n) (A := A)
  | solve | apply _root_.mem_negativeSemidefiniteMatrices_iff <;> assumption
  | solve | symm; apply _root_.mem_negativeSemidefiniteMatrices_iff <;> assumption

#print axioms recovered_6

theorem recovered_7 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ negativeDefiniteMatrices n ↔ (-A).PosDef := by
  first
  | exact _root_.mem_negativeDefiniteMatrices_iff
  | exact _root_.mem_negativeDefiniteMatrices_iff (n := n) (A := A)
  | solve | apply _root_.mem_negativeDefiniteMatrices_iff <;> assumption
  | solve | symm; apply _root_.mem_negativeDefiniteMatrices_iff <;> assumption

#print axioms recovered_7

theorem recovered_8 (n : ℕ) :
    positiveDefiniteMatrices n ⊆ positiveSemidefiniteMatrices n := by
  first
  | exact _root_.positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices
  | exact _root_.positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices (n := n)
  | solve | apply _root_.positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices <;> assumption
  | solve | symm; apply _root_.positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices <;> assumption

#print axioms recovered_8

theorem recovered_9 (n : ℕ) :
    positiveSemidefiniteMatrices n ⊆
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
        Set (Matrix (Fin n) (Fin n) ℝ)) := by
  first
  | exact _root_.positiveSemidefiniteMatrices_subset_symmetricMatrices
  | exact _root_.positiveSemidefiniteMatrices_subset_symmetricMatrices (n := n)
  | solve | apply _root_.positiveSemidefiniteMatrices_subset_symmetricMatrices <;> assumption
  | solve | symm; apply _root_.positiveSemidefiniteMatrices_subset_symmetricMatrices <;> assumption

#print axioms recovered_9
end



end Recovery_F_81fa9a00df121060c6ddbfae
