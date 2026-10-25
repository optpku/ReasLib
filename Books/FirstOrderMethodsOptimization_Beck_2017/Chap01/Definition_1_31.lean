module

public import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.PosDef

/- Definition 1.31 (1): `positiveSemidefiniteMatrices n` is the set `𝕊_+^n` of real `n × n`
positive semidefinite matrices. -/
#check (positiveSemidefiniteMatrices : (n : ℕ) → Set (Matrix (Fin n) (Fin n) ℝ))

/- Definition 1.31 (2): `positiveDefiniteMatrices n` is the set `𝕊_{++}^n` of real `n × n`
positive definite matrices. -/
#check (positiveDefiniteMatrices : (n : ℕ) → Set (Matrix (Fin n) (Fin n) ℝ))

/- Definition 1.31 (3): `negativeSemidefiniteMatrices n` is the set `𝕊_-^n` of real `n × n`
negative semidefinite matrices. -/
#check (negativeSemidefiniteMatrices : (n : ℕ) → Set (Matrix (Fin n) (Fin n) ℝ))

/- Definition 1.31 (4): `negativeDefiniteMatrices n` is the set `𝕊_{--}^n` of real `n × n`
negative definite matrices. -/
#check (negativeDefiniteMatrices : (n : ℕ) → Set (Matrix (Fin n) (Fin n) ℝ))

/- Definition 1.31: a real matrix belongs to `𝕊_+^n` exactly when it is positive semidefinite. -/
#check (mem_positiveSemidefiniteMatrices_iff : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    A ∈ positiveSemidefiniteMatrices n ↔ A.PosSemidef)

/- Definition 1.31: a real matrix belongs to `𝕊_{++}^n` exactly when it is positive definite. -/
#check (mem_positiveDefiniteMatrices_iff : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    A ∈ positiveDefiniteMatrices n ↔ A.PosDef)

/- Definition 1.31: a real matrix belongs to `𝕊_-^n` exactly when its negation is
positive semidefinite. -/
#check (mem_negativeSemidefiniteMatrices_iff : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    A ∈ negativeSemidefiniteMatrices n ↔ (-A).PosSemidef)

/- Definition 1.31: a real matrix belongs to `𝕊_{--}^n` exactly when its negation is
positive definite. -/
#check (mem_negativeDefiniteMatrices_iff : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    A ∈ negativeDefiniteMatrices n ↔ (-A).PosDef)

/- Definition 1.31: every positive definite real matrix is positive semidefinite. -/
#check (positiveDefiniteMatrices_subset_positiveSemidefiniteMatrices : ∀ (n : ℕ),
    positiveDefiniteMatrices n ⊆ positiveSemidefiniteMatrices n)

/- Definition 1.31: every positive semidefinite real matrix belongs to the symmetric
matrix space `𝕊^n`. -/
#check (positiveSemidefiniteMatrices_subset_symmetricMatrices : ∀ (n : ℕ),
    positiveSemidefiniteMatrices n ⊆
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
        Set (Matrix (Fin n) (Fin n) ℝ)))
