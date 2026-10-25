module
public import Mathlib.Data.Real.Basic
public import ReasLib.LinearAlgebra.Matrix.Permutation

@[expose] public section
section

variable {n : ℕ}

#check (Matrix.permutationMatrices (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))

/- Definition 7.6: The set of all `n × n` real permutation matrices, denoted by `Λ_n`,
is the range of the canonical map sending a permutation of `Fin n` to its permutation matrix. -/
#check (Matrix.permutationMatrices_def (Fin n) ℝ :
    Matrix.permutationMatrices (Fin n) ℝ =
      Set.range (fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix ℝ))

#check (Matrix.permMatrix_mem_permutationMatrices :
    ∀ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ ∈ Matrix.permutationMatrices (Fin n) ℝ)

#check (Matrix.permutationMatrices_nonempty (Fin n) ℝ :
    Set.Nonempty (Matrix.permutationMatrices (Fin n) ℝ))

#check (Matrix.mem_permutationMatrices_iff :
    ∀ A : Matrix (Fin n) (Fin n) ℝ,
      A ∈ Matrix.permutationMatrices (Fin n) ℝ ↔
        ∃ σ : Equiv.Perm (Fin n), A = σ.permMatrix ℝ)

end
