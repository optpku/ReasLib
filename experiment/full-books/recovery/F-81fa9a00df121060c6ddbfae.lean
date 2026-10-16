import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_31
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_81fa9a00df121060c6ddbfae



-- Declarations for this item will be appended below by the statement pipeline.

section

/-  Definition 1.31 (1): `positiveSemidefiniteMatrices n` is the set `𝕊_+^n` of real `n × n`
positive semidefinite matrices. -/

def recovered_0 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosSemidef

/-  Definition 1.31 (2): `positiveDefiniteMatrices n` is the set `𝕊_{++}^n` of real `n × n`
positive definite matrices. -/

example : @recovered_0 = @_root_.positiveSemidefiniteMatrices := rfl
#print axioms recovered_0

def recovered_1 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosDef

/-  Definition 1.31 (3): `negativeSemidefiniteMatrices n` is the set `𝕊_-^n` of real `n × n`
negative semidefinite matrices. -/

example : @recovered_1 = @_root_.positiveDefiniteMatrices := rfl
#print axioms recovered_1

def recovered_2 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  fun A ↦ (-A).PosSemidef

/-  Definition 1.31 (4): `negativeDefiniteMatrices n` is the set `𝕊_{--}^n` of real `n × n`
negative definite matrices. -/

example : @recovered_2 = @_root_.negativeSemidefiniteMatrices := rfl
#print axioms recovered_2

def recovered_3 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  fun A ↦ (-A).PosDef

/-  A real matrix belongs to `𝕊_+^n` exactly when it is positive semidefinite. -/

example : @recovered_3 = @_root_.negativeDefiniteMatrices := rfl
#print axioms recovered_3

theorem recovered_4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveSemidefiniteMatrices n ↔ A.PosSemidef := by
  first
  | exact _root_.mem_positiveSemidefiniteMatrices_iff
  | exact _root_.mem_positiveSemidefiniteMatrices_iff (n := n) (A := A)
  | solve | apply _root_.mem_positiveSemidefiniteMatrices_iff <;> assumption

#print axioms recovered_4

theorem recovered_5 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ positiveDefiniteMatrices n ↔ A.PosDef := by
  first
  | exact _root_.mem_positiveDefiniteMatrices_iff
  | exact _root_.mem_positiveDefiniteMatrices_iff (n := n) (A := A)
  | solve | apply _root_.mem_positiveDefiniteMatrices_iff <;> assumption

#print axioms recovered_5

theorem recovered_6 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ negativeSemidefiniteMatrices n ↔ (-A).PosSemidef := by
  first
  | exact _root_.mem_negativeSemidefiniteMatrices_iff
  | exact _root_.mem_negativeSemidefiniteMatrices_iff (n := n) (A := A)
  | solve | apply _root_.mem_negativeSemidefiniteMatrices_iff <;> assumption

#print axioms recovered_6

theorem recovered_7 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ negativeDefiniteMatrices n ↔ (-A).PosDef := by
  first
  | exact _root_.mem_negativeDefiniteMatrices_iff
  | exact _root_.mem_negativeDefiniteMatrices_iff (n := n) (A := A)
  | solve | apply _root_.mem_negativeDefiniteMatrices_iff <;> assumption

#print axioms recovered_7

theorem recovered_8 (n : ℕ) :
    positiveDefiniteMatrices n ⊆ positiveSemidefiniteMatrices n := by
  first
  | exact _root_.positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices
  | exact _root_.positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices (n := n)
  | solve | apply _root_.positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices <;> assumption

#print axioms recovered_8

theorem recovered_9 (n : ℕ) :
    positiveSemidefiniteMatrices n ⊆
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
        Set (Matrix (Fin n) (Fin n) ℝ)) := by
  first
  | exact _root_.positiveSemidefiniteMatrices_subset_symmetricMatrices
  | exact _root_.positiveSemidefiniteMatrices_subset_symmetricMatrices (n := n)
  | solve | apply _root_.positiveSemidefiniteMatrices_subset_symmetricMatrices <;> assumption

#print axioms recovered_9
end



end Recovery_F_81fa9a00df121060c6ddbfae
