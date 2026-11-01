import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_1
import ReasLib.LinearAlgebra.Matrix.Permutation
import ReasLib.Order.Rearrangement
import ReasLib.Analysis.FunctionSymmetry.PermutationSymmetry

notation "Λ[" n "]" => permutationOrthogonalFamily n
postfix:max "↓" => descendingRearrangement

section

variable {n : ℕ}

#check (permMatrix_mem_orthogonalGroup :
  ∀ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ)

#check (permutationOrthogonalMatrix :
  Equiv.Perm (Fin n) → Matrix.orthogonalGroup (Fin n) ℝ)

#check (permutationOrthogonalFamily :
  (n : ℕ) → Set (Matrix.orthogonalGroup (Fin n) ℝ))

#check (descendingRearrangement : (Fin n → ℝ) → Fin n → ℝ)

/- Definition 7.8: a proper extended-real-valued function on `ℝ^n` is permutation symmetric when
it is invariant under every permutation matrix. -/
#check (IsPermutationSymmetricFunction : ((Fin n → ℝ) → EReal) → Prop)

#check (permutationOrthogonalMatrix_smul :
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
    permutationOrthogonalMatrix σ • x = x ∘ σ)

#check (descendingRearrangement_comp_perm :
  ∀ (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), (x ∘ σ)↓ = x↓)

#check (descendingRearrangement_eq_sort_perm_smul :
  ∀ x : Fin n → ℝ,
    permutationOrthogonalMatrix (Tuple.sort x * Fin.revPerm) • x = x↓)

#check (isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement :
  ∀ f : (Fin n → ℝ) → EReal,
    IsPermutationSymmetricFunction f ↔
      IsProperExtendedRealFunction f ∧ ∀ x, f x = f x↓)

end
