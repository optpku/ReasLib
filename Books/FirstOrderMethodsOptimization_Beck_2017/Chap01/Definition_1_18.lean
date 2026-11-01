import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_17
import ReasLib.Analysis.Matrix.PosDef
import ReasLib.LinearAlgebra.Matrix.PosDef
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

open Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/- Definition 1.18: when `ℝ^n` is endowed with the dot product, the associated Euclidean norm
is the canonical `l_2`-norm on `EuclideanSpace ℝ (Fin n)`, provided by `EuclideanSpace.norm_eq`. -/
#check (EuclideanSpace.norm_eq : ∀ x : EuclideanSpace ℝ (Fin n),
  ‖x‖ = Real.sqrt (∑ i, ‖x i‖ ^ (2 : ℕ)))

/- Definition 1.18: the Euclidean norm on `ℝ^n` is the square root of the sum of the
coordinate squares. -/
#check (euclideanSpace_norm_eq_sqrt_sum_sq : ∀ x : EuclideanSpace ℝ (Fin n),
  ‖x‖ = √(∑ i, x i ^ (2 : ℕ)))

/- Definition 1.18: for a positive definite matrix `Q`, the induced norm on `ℝ^n` is the
`Q`-norm obtained from `Matrix.toNormedAddCommGroup`. -/
#check (Matrix.qNorm : ∀ (Q : Matrix (Fin n) (Fin n) ℝ),
  Q.PosDef → (Fin n → ℝ) → ℝ)

/- Definition 1.18: the norm induced by a positive definite matrix is the square root
of its quadratic form. -/
#check (norm_eq_sqrt_dotProduct_mulVec_of_posDef :
  ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ),
    Q.qNorm hQ x = √(dotProduct x (Q.mulVec x)))

/- Definition 1.18: the squared `Q`-norm is the matrix self-pairing `xᵀ Q x`. -/
#check (qNorm_sq_eq_dotProduct_mulVec_self :
  ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ),
    Q.qNorm hQ x ^ (2 : ℕ) = dotProduct x (Q.mulVec x))

/- Definition 1.18: the squared `Q`-norm is the `Q`-inner self-pairing. -/
#check (qNorm_sq_eq_qInner_self :
  ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ),
    Q.qNorm hQ x ^ (2 : ℕ) = Q.qInner hQ x x)
