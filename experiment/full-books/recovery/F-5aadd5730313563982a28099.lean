import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_18
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5aadd5730313563982a28099



-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

namespace Matrix

/-  The source-facing `Q`-norm on `ℝ^n` induced by the canonical owner
`Matrix.toNormedAddCommGroup`. -/

abbrev recovered_0 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) : ℝ :=
  let qSeminormed : SeminormedAddCommGroup (Fin n → ℝ) := Q.toSeminormedAddCommGroup hQ.posSemidef
  letI := qSeminormed
  let qNormed : NormedAddCommGroup (Fin n → ℝ) := Q.toNormedAddCommGroup hQ
  letI := qNormed
  letI : Norm (Fin n → ℝ) := qNormed.toNorm
  letI := Q.toInnerProductSpace hQ.posSemidef
  ‖x‖


example : @Matrix.recovered_0 = @_root_.Matrix.qNorm := rfl
#print axioms Matrix.recovered_0
end Matrix

/- Definition 1.18: when `ℝ^n` is endowed with the dot product, the associated Euclidean norm
is the canonical `l_2`-norm on `EuclideanSpace ℝ (Fin n)`, provided by `EuclideanSpace.norm_eq`. -/
#check (EuclideanSpace.norm_eq : ∀ x : EuclideanSpace ℝ (Fin n),
  ‖x‖ = Real.sqrt (∑ i, ‖x i‖ ^ (2 : ℕ)))

-- Proof sketch: start from `EuclideanSpace.norm_eq` and simplify the real coordinate terms using
-- `Real.norm_eq_abs`, so that `|x i|^2 = x i^2`.
/-  The Euclidean norm on `ℝ^n` is the square root of the sum of the coordinate squares. -/

theorem recovered_1 (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = √(∑ i, x i ^ (2 : ℕ)) := by
  first
  | exact _root_.euclideanSpace_norm_eq_sqrt_sum_sq
  | exact _root_.euclideanSpace_norm_eq_sqrt_sum_sq (x := x)
  | solve | apply _root_.euclideanSpace_norm_eq_sqrt_sum_sq <;> assumption

#print axioms recovered_1

theorem recovered_2 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (x : Fin n → ℝ) :
    let qSeminormed : SeminormedAddCommGroup (Fin n → ℝ) := Q.toSeminormedAddCommGroup hQ.posSemidef
    letI := qSeminormed
    let qNormed : NormedAddCommGroup (Fin n → ℝ) := Q.toNormedAddCommGroup hQ
    letI := qNormed
    letI : Norm (Fin n → ℝ) := qNormed.toNorm
    letI : InnerProductSpace ℝ (Fin n → ℝ) := Q.toInnerProductSpace hQ.posSemidef
    ‖x‖ = √(dotProduct x (Q.mulVec x)) := by
  first
  | exact _root_.norm_eq_sqrt_dotProduct_mulVec_of_posDef
  | exact _root_.norm_eq_sqrt_dotProduct_mulVec_of_posDef (Q := Q) (hQ := hQ) (x := x)
  | solve | apply _root_.norm_eq_sqrt_dotProduct_mulVec_of_posDef <;> assumption

#print axioms recovered_2

theorem recovered_3 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qNorm hQ x ^ (2 : ℕ) = Q.qInner hQ x x := by
  rw [_root_.qInner_eq_dotProduct_mulVec_of_posDef]
  exact _root_.qNorm_sq_eq_dotProduct_mulVec_self Q hQ x

#print axioms recovered_3


end


end Recovery_F_5aadd5730313563982a28099
