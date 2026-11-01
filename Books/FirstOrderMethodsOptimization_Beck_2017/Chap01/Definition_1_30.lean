module

public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_29
public import ReasLib.Analysis.Matrix.Symmetric
public import ReasLib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

open scoped BigOperators Matrix

/- Definition 1.30: the textbook notation `𝕊^n` is the canonical self-adjoint submodule of real
`n × n` matrices. -/
#check (symmetricMatrices : (n : ℕ) → Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))

/- Definition 1.30: `𝕊^n` is the real vector subspace of `n × n` matrices consisting of the
symmetric matrices; a real `n × n` matrix belongs to `𝕊^n` exactly when it equals its transpose. -/
#check (mem_symmetricMatrices_iff : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ},
    A ∈ symmetricMatrices n ↔ Aᵀ = A)

/- Definition 1.30: on `𝕊^n` the textbook dot product is the trace pairing `Tr(AB)`, equivalently
the entrywise double sum. -/
#check (matrixDotProduct_eq_sum_mul_symmetricMatrices : ∀ {n : ℕ} (A B : symmetricMatrices n),
    Matrix.trace ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ i, ∑ j, (A : Matrix (Fin n) (Fin n) ℝ) i j * (B : Matrix (Fin n) (Fin n) ℝ) i j)
