module
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup

@[expose] public section

universe u v

/- Definition 1.32: The set of all `n × n` orthogonal real matrices is represented in mathlib by
`Matrix.orthogonalGroup`; for matrices indexed by `Fin n`, this is `Matrix.orthogonalGroup (Fin n) ℝ`. -/
#check (Matrix.mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one :
    ∀ {n : Type u} [Fintype n] [DecidableEq n] {R : Type v} [CommRing R] {A : Matrix n n R},
      A ∈ Matrix.orthogonalGroup n R ↔
        A * A.transpose = 1 ∧ A.transpose * A = 1)
