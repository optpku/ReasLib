import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5277c56a24f39c8fdf090bfe



-- Declarations for this item will be appended below by the statement pipeline.

namespace Matrix

section

variable {n : ℕ}

/-  A real square matrix is a generalized permutation matrix if every entry is `0`, `1`, or `-1`,
and each row and each column contains exactly one nonzero entry. -/

abbrev IsGeneralizedPermutation := @_root_.Matrix.IsGeneralizedPermutation

instance : IsGeneralizedPermutation (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine
    { entry_eq_zero_or_one_or_neg_one := ?_
      row_existsUnique_ne_zero := ?_
      col_existsUnique_ne_zero := ?_ }
  · intro i j
    -- Identity-matrix entries are `1` on the diagonal and `0` off the diagonal.
    by_cases hij : i = j
    · right
      left
      subst j
      simp
    · left
      simp [hij]
  · intro i
    -- In row `i`, the diagonal position `i` is the unique nonzero entry.
    refine ⟨i, ?_, ?_⟩
    · simp
    · intro j hj
      by_contra hji
      have hij : ¬i = j := by
        simpa [eq_comm] using hji
      exact hj (by simp [hij])
  · intro j
    -- In column `j`, the diagonal position `j` is the unique nonzero entry.
    refine ⟨j, ?_, ?_⟩
    · simp
    · intro i hi
      by_contra hij
      exact hi (by simp [hij])

end

end Matrix

section

variable {n : ℕ}

/-  Definition 7.7: `generalizedPermutationMatrices n` is the set of all real `n × n`
generalized permutation matrices, denoted in the text by `Λ^G_n`. -/

def recovered_2 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | Matrix.IsGeneralizedPermutation A}

-- Proof sketch: unfold `generalizedPermutationMatrices`; the right-hand side is exactly the
-- defining set of matrices satisfying `Matrix.IsGeneralizedPermutation`.
/-  The defining formula for `generalizedPermutationMatrices n` is the set of matrices satisfying
`Matrix.IsGeneralizedPermutation`. -/

example : @recovered_2 = @_root_.generalizedPermutationMatrices := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 (n : ℕ) :
    generalizedPermutationMatrices n = {A | Matrix.IsGeneralizedPermutation A} := by
  first
  | exact _root_.generalizedPermutationMatrices_def
  | solve | apply _root_.generalizedPermutationMatrices_def <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 :
    (1 : Matrix (Fin n) (Fin n) ℝ) ∈ generalizedPermutationMatrices n := by
  first
  | exact _root_.one_mem_generalizedPermutationMatrices
  | solve | apply _root_.one_mem_generalizedPermutationMatrices <;> assumption

#print axioms recovered_4

theorem recovered_5 (n : ℕ) :
    Set.Nonempty (generalizedPermutationMatrices n) := by
  first
  | exact _root_.generalizedPermutationMatrices_nonempty
  | solve | apply _root_.generalizedPermutationMatrices_nonempty <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ Λᴳ[n] ↔ Matrix.IsGeneralizedPermutation A := by
  first
  | exact _root_.mem_generalizedPermutationMatrices_iff
  | solve | apply _root_.mem_generalizedPermutationMatrices_iff <;> assumption

#print axioms recovered_6
end



end Recovery_F_5277c56a24f39c8fdf090bfe
