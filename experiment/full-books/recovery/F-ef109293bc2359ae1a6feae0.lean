import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ef109293bc2359ae1a6feae0




-- Declarations for this item will be appended below by the statement pipeline.

section

variable {n : ℕ}

-- Proof sketch: permutation matrices are orthogonal because their transpose is the permutation
-- matrix of the inverse permutation, so the product with the transpose is the identity matrix.
/-  Permutation matrices over `ℝ` lie in the orthogonal group. -/

theorem recovered_0 (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  first
  | exact _root_.permMatrix_mem_orthogonalGroup
  | exact _root_.permMatrix_mem_orthogonalGroup (σ := σ)
  | solve | apply _root_.permMatrix_mem_orthogonalGroup <;> assumption

#print axioms recovered_0

noncomputable def recovered_1 (σ : Equiv.Perm (Fin n)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨σ.permMatrix ℝ, permMatrix_mem_orthogonalGroup σ⟩

/-  The family `Λ_n` of coordinate-permutation orthogonal matrices of `ℝ^n`. -/

example : @recovered_1 = @_root_.permutationOrthogonalMatrix := rfl
#print axioms recovered_1

noncomputable def recovered_2 (n : ℕ) :
    Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Set.range permutationOrthogonalMatrix


example : @recovered_2 = @_root_.permutationOrthogonalFamily := rfl
#print axioms recovered_2

/-  The decreasing rearrangement `x↓` of a vector `x` is obtained by sorting its coordinates in
weakly decreasing order. -/

noncomputable def recovered_3 (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort x ∘ Fin.revPerm


/-  Definition 7.8: a proper extended-real-valued function on `ℝ^n` is permutation symmetric when
it is invariant under every permutation matrix. -/

example : @recovered_3 = @_root_.descendingRearrangement := rfl
#print axioms recovered_3

abbrev recovered_4 (f : (Fin n → ℝ) → EReal) : Prop :=
  IsSymmetricFunction Λ[n] f

/-  Helper for Definition 7.8: the orthogonal action of a permutation matrix just reindexes the
coordinates of the vector. -/

example : @recovered_4 = @_root_.IsPermutationSymmetricFunction := rfl
#print axioms recovered_4

lemma recovered_5
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permutationOrthogonalMatrix σ • x = x ∘ σ := by
  first
  | exact _root_.permutationOrthogonalMatrix_smul
  | exact _root_.permutationOrthogonalMatrix_smul (σ := σ) (x := x)
  | solve | apply _root_.permutationOrthogonalMatrix_smul <;> assumption

#print axioms recovered_5

lemma recovered_6
    (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (x ∘ σ)↓ = x↓ := by
  first
  | exact _root_.descendingRearrangement_comp_perm
  | exact _root_.descendingRearrangement_comp_perm (x := x) (σ := σ)
  | solve | apply _root_.descendingRearrangement_comp_perm <;> assumption

#print axioms recovered_6

lemma recovered_7
    (x : Fin n → ℝ) :
    permutationOrthogonalMatrix (Tuple.sort x * Fin.revPerm) • x = x↓ := by
  first
  | exact _root_.descendingRearrangement_eq_sort_perm_smul
  | exact _root_.descendingRearrangement_eq_sort_perm_smul (x := x)
  | solve | apply _root_.descendingRearrangement_eq_sort_perm_smul <;> assumption

#print axioms recovered_7

theorem recovered_8
    (f : (Fin n → ℝ) → EReal) :
    IsPermutationSymmetricFunction f ↔
      IsProperExtendedRealFunction f ∧ ∀ x, f x = f x↓ := by
  first
  | exact _root_.isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement
  | exact _root_.isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement (f := f)
  | solve | apply _root_.isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement <;> assumption

#print axioms recovered_8
end



end Recovery_F_ef109293bc2359ae1a6feae0
