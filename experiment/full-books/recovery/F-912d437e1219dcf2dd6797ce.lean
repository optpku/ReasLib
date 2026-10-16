import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_912d437e1219dcf2dd6797ce



-- Declarations for this item will be appended below by the statement pipeline.

section

variable {n : ℕ}

/-  Definition 7.6: `permutationMatrices n` is the set of all `n × n` real permutation matrices,
denoted in the text by `Λ_n`; equivalently, it is the range of the canonical map sending a
permutation of `Fin n` to its permutation matrix. -/

def recovered_0 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Set.range fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ

-- Proof sketch: unfold `permutationMatrices`; the right-hand side is exactly the defining
-- range used in the declaration.
/-  The defining formula for `permutationMatrices n` is the range of the permutation-matrix map
from permutations of `Fin n`. -/

example : @recovered_0 = @_root_.permutationMatrices := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (n : ℕ) :
    permutationMatrices n = Set.range (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ) := by
  first
  | exact _root_.permutationMatrices_def
  | solve | apply _root_.permutationMatrices_def <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ permutationMatrices n := by
  first
  | exact _root_.permMatrix_mem_permutationMatrices
  | solve | apply _root_.permMatrix_mem_permutationMatrices <;> assumption

#print axioms recovered_2

theorem recovered_3 (n : ℕ) : Set.Nonempty (permutationMatrices n) := by
  first
  | exact _root_.permutationMatrices_nonempty
  | solve | apply _root_.permutationMatrices_nonempty <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ permutationMatrices n ↔ ∃ σ : Equiv.Perm (Fin n), A = σ.permMatrix ℝ := by
  first
  | exact _root_.mem_permutationMatrices_iff
  | solve | apply _root_.mem_permutationMatrices_iff <;> assumption

#print axioms recovered_4
end



end Recovery_F_912d437e1219dcf2dd6797ce
