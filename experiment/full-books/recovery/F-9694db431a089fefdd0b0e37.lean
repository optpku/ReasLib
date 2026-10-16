import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9694db431a089fefdd0b0e37

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

namespace Matrix

/-  The dual norm of the Euclidean pairing functional `y ↦ xᵀ y` when `ℝ^n` is endowed with the
`Q`-norm induced by a positive definite matrix `Q`. -/

abbrev recovered_0 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) : ℝ :=
  let qSeminormed : SeminormedAddCommGroup (Fin n → ℝ) := Q.toSeminormedAddCommGroup hQ.posSemidef
  letI := qSeminormed
  let qNormed : NormedAddCommGroup (Fin n → ℝ) := Q.toNormedAddCommGroup hQ
  letI := qNormed
  letI : Norm (Fin n → ℝ) := qNormed.toNorm
  letI : InnerProductSpace ℝ (Fin n → ℝ) := Q.toInnerProductSpace hQ.posSemidef
  dualNorm (dotProductBilin ℝ ℝ x)


example : @Matrix.recovered_0 = @_root_.Matrix.qDualNorm := rfl
#print axioms Matrix.recovered_0
end Matrix

namespace Matrix

/-  The Euclidean pairing `xᵀ y` is represented in the `Q`-geometry by the vector `Q⁻¹ x`. -/

theorem recovered_1
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x y : Fin n → ℝ) :
    Q.qInner hQ (Q⁻¹.mulVec x) y = dotProduct x y := by
  first
  | exact _root_.Matrix.qInner_invMulVec_eq_dotProduct
  | exact _root_.Matrix.qInner_invMulVec_eq_dotProduct (Q := Q) (hQ := hQ) (x := x) (y := y)
  | solve | apply _root_.Matrix.qInner_invMulVec_eq_dotProduct <;> assumption

#print axioms Matrix.recovered_1
end Matrix

/-  Helper for Proposition 1.10: the source-facing `Q`-norm is the quadratic-form square root. -/

private lemma recovered_2
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qNorm hQ x = Real.sqrt (dotProduct x (Q.mulVec x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qNorm_eq_sqrt_dotProduct_mulVec_of_posDef")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qNorm_eq_sqrt_dotProduct_mulVec_of_posDef") (Q := Q) (hQ := hQ) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qNorm_eq_sqrt_dotProduct_mulVec_of_posDef") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qNorm hQ (Q⁻¹.mulVec x) = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qNorm_invMulVec_eq_sqrt_dotProduct_inv_mulVec")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qNorm_invMulVec_eq_sqrt_dotProduct_inv_mulVec") (Q := Q) (hQ := hQ) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qNorm_invMulVec_eq_sqrt_dotProduct_inv_mulVec") <;> assumption

#print axioms recovered_3

private lemma recovered_4
    (w x : Fin n → ℝ) :
    dotProduct x ((diagonal w).mulVec x) = ∑ i, w i * x i ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.dotProduct_diagonal_mulVec_eq_sum_weight_mul_sq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.dotProduct_diagonal_mulVec_eq_sum_weight_mul_sq") (w := w) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.dotProduct_diagonal_mulVec_eq_sum_weight_mul_sq") <;> assumption

#print axioms recovered_4

private lemma recovered_5
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    dotProduct x ((diagonal w)⁻¹.mulVec x) = ∑ i, (w i)⁻¹ * x i ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.dotProduct_invDiagonal_mulVec_eq_sum_invWeight_mul_sq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.dotProduct_invDiagonal_mulVec_eq_sum_invWeight_mul_sq") (w := w) (hw := hw) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.dotProduct_invDiagonal_mulVec_eq_sum_invWeight_mul_sq") <;> assumption

#print axioms recovered_5

private lemma recovered_6
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qDualNorm hQ x = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qDualNorm_eq_sqrt_dotProduct_inv_mulVec")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qDualNorm_eq_sqrt_dotProduct_inv_mulVec") (Q := Q) (hQ := hQ) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_10.0.qDualNorm_eq_sqrt_dotProduct_inv_mulVec") <;> assumption

#print axioms recovered_6

theorem recovered_7
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qDualNorm hQ x = Q.qNorm hQ (Q⁻¹.mulVec x) := by
  first
  | exact _root_.dual_qNorm_eq_qNorm_invMulVec
  | exact _root_.dual_qNorm_eq_qNorm_invMulVec (Q := Q) (hQ := hQ) (x := x)
  | solve | apply _root_.dual_qNorm_eq_qNorm_invMulVec <;> assumption

#print axioms recovered_7

theorem recovered_8
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qDualNorm hQ x = Real.sqrt (dotProduct x (Q⁻¹.mulVec x)) := by
  first
  | exact _root_.dual_qNorm_eq_sqrt_dotProduct_inv_mulVec
  | exact _root_.dual_qNorm_eq_sqrt_dotProduct_inv_mulVec (Q := Q) (hQ := hQ) (x := x)
  | solve | apply _root_.dual_qNorm_eq_sqrt_dotProduct_inv_mulVec <;> assumption

#print axioms recovered_8

theorem recovered_9 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qDualNorm hQ x = Q⁻¹.qNorm hQ.inv x := by
  first
  | exact _root_.dual_qNorm_eq_inv_qNorm
  | exact _root_.dual_qNorm_eq_inv_qNorm (Q := Q) (hQ := hQ) (x := x)
  | solve | apply _root_.dual_qNorm_eq_inv_qNorm <;> assumption

#print axioms recovered_9

theorem recovered_10
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    (diagonal w).qNorm (PosDef.diagonal hw) x =
      Real.sqrt (∑ i, w i * x i ^ (2 : ℕ)) := by
  first
  | exact _root_.diagonal_qNorm_eq_sqrt_sum_weight_mul_sq
  | exact _root_.diagonal_qNorm_eq_sqrt_sum_weight_mul_sq (w := w) (hw := hw) (x := x)
  | solve | apply _root_.diagonal_qNorm_eq_sqrt_sum_weight_mul_sq <;> assumption

#print axioms recovered_10

theorem recovered_11
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    (diagonal w).qDualNorm (PosDef.diagonal hw) x =
      Real.sqrt (∑ i, (w i)⁻¹ * x i ^ (2 : ℕ)) := by
  first
  | exact _root_.dual_diagonal_qNorm_eq_sqrt_sum_invWeight_mul_sq
  | exact _root_.dual_diagonal_qNorm_eq_sqrt_sum_invWeight_mul_sq (w := w) (hw := hw) (x := x)
  | solve | apply _root_.dual_diagonal_qNorm_eq_sqrt_sum_invWeight_mul_sq <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_9694db431a089fefdd0b0e37
