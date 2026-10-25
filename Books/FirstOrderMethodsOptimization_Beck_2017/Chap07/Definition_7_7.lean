module

public import ReasLib.LinearAlgebra.Matrix.Permutation

@[expose] public section

notation "Λᴳ[" n "]" => generalizedPermutationMatrices n

section

variable {n : ℕ}

#check (Matrix.IsGeneralizedPermutation : Matrix (Fin n) (Fin n) ℝ → Prop)

#check (Matrix.IsGeneralizedPermutation.one_instance (n := n) :
  Matrix.IsGeneralizedPermutation (1 : Matrix (Fin n) (Fin n) ℝ))

#check (generalizedPermutationMatrices n : Set (Matrix (Fin n) (Fin n) ℝ))

/- Definition 7.7: The generalized permutation matrices are precisely the real square matrices
satisfying the generalized permutation predicate. -/
#check (_root_.generalizedPermutationMatrices_def n :
  generalizedPermutationMatrices n =
    {A : Matrix (Fin n) (Fin n) ℝ | Matrix.IsGeneralizedPermutation A})

#check (one_mem_generalizedPermutationMatrices (n := n) :
  (1 : Matrix (Fin n) (Fin n) ℝ) ∈ generalizedPermutationMatrices n)

#check (generalizedPermutationMatrices_nonempty n :
  Set.Nonempty (generalizedPermutationMatrices n))

#check (mem_generalizedPermutationMatrices_iff :
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A ∈ Λᴳ[n] ↔ Matrix.IsGeneralizedPermutation A)

end
