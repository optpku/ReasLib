import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_13
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_16
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_29
import ReasLib.Analysis.Matrix.TraceRepresentation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b24a15eedb0931c47984954a

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




                                                                               

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

section

variable {m n k : ℕ}

                                                                             

def recovered_0 (A : Fin k → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun X := (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ Matrix.trace ((A i)ᵀ * X)
  map_add' X Y := by
    ext i
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext i
    simp [Matrix.mul_smul, Matrix.trace_smul]

                                                                               
                   

example : @recovered_0 = (by first | exact @_root_.matrixTraceRepresentation | (apply _root_.matrixTraceRepresentation <;> assumption) | (intros; apply _root_.matrixTraceRepresentation <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin k) :
    matrixTraceRepresentation A X i = Matrix.trace ((A i)ᵀ * X) := by
  first
  | exact _root_.matrixTraceRepresentation_apply
  | exact _root_.matrixTraceRepresentation_apply (A := A) (X := X) (i := i)
  | solve | apply _root_.matrixTraceRepresentation_apply <;> assumption
  | solve | symm; apply _root_.matrixTraceRepresentation_apply <;> assumption

#print axioms recovered_1

private theorem recovered_2
    (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    Matrix.trace (((∑ i, y i • A i)ᵀ) * X) =
      ∑ i, y i * Matrix.trace ((A i)ᵀ * X) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TraceRepresentation.0.trace_sum_smul_transpose_mul")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TraceRepresentation.0.trace_sum_smul_transpose_mul") (A := A) (X := X) (y := y)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TraceRepresentation.0.trace_sum_smul_transpose_mul") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TraceRepresentation.0.trace_sum_smul_transpose_mul") <;> assumption

#print axioms recovered_2

theorem recovered_3
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X)) :
    𝒜 = matrixTraceRepresentation A := by
  first
  | exact _root_.eq_matrixTraceRepresentation
  | exact _root_.eq_matrixTraceRepresentation (𝒜 := 𝒜) (A := A) (h𝒜 := h𝒜)
  | solve | apply _root_.eq_matrixTraceRepresentation <;> assumption
  | solve | symm; apply _root_.eq_matrixTraceRepresentation <;> assumption

#print axioms recovered_3

theorem recovered_4
    (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ⟪matrixTraceRepresentation A X, y⟫ =
      Matrix.trace (((∑ i, y i • A i)ᵀ) * X) := by
  first
  | exact _root_.matrixTraceRepresentation_adjoint
  | exact _root_.matrixTraceRepresentation_adjoint (A := A) (X := X) (y := y)
  | solve | apply _root_.matrixTraceRepresentation_adjoint <;> assumption
  | solve | symm; apply _root_.matrixTraceRepresentation_adjoint <;> assumption

#print axioms recovered_4

theorem recovered_5
    (A : Fin k → Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    (matrixTraceRepresentation A).adjoint y = ∑ i, y i • A i := by
  first
  | exact _root_.matrixTraceRepresentation_adjoint_eq
  | exact _root_.matrixTraceRepresentation_adjoint_eq (A := A) (y := y)
  | solve | apply _root_.matrixTraceRepresentation_adjoint_eq <;> assumption
  | solve | symm; apply _root_.matrixTraceRepresentation_adjoint_eq <;> assumption

#print axioms recovered_5

theorem recovered_6
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ⟪𝒜 X, y⟫ = Matrix.trace (((∑ i, y i • A i)ᵀ) * X) := by
  first
  | exact _root_.matrix_trace_representation_adjoint
  | exact _root_.matrix_trace_representation_adjoint (𝒜 := 𝒜) (A := A) (h𝒜 := h𝒜) (X := X) (y := y)
  | solve | apply _root_.matrix_trace_representation_adjoint <;> assumption
  | solve | symm; apply _root_.matrix_trace_representation_adjoint <;> assumption

#print axioms recovered_6

theorem recovered_7
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (X : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    ∑ i, (𝒜 X) i * y i = Matrix.trace (((∑ i, y i • A i)ᵀ) * X) := by
  first
  | exact _root_.matrix_trace_representation_adjoint_spec
  | exact _root_.matrix_trace_representation_adjoint_spec (𝒜 := 𝒜) (A := A) (h𝒜 := h𝒜) (X := X) (y := y)
  | solve | apply _root_.matrix_trace_representation_adjoint_spec <;> assumption
  | solve | symm; apply _root_.matrix_trace_representation_adjoint_spec <;> assumption

#print axioms recovered_7

theorem recovered_8
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin k)}
    {A : Fin k → Matrix (Fin m) (Fin n) ℝ}
    (h𝒜 : ∀ X i, 𝒜 X i = Matrix.trace ((A i)ᵀ * X))
    (y : EuclideanSpace ℝ (Fin k)) :
    𝒜.adjoint y = ∑ i, y i • A i := by
  first
  | exact _root_.matrix_trace_representation_adjoint_eq
  | exact _root_.matrix_trace_representation_adjoint_eq (𝒜 := 𝒜) (A := A) (h𝒜 := h𝒜) (y := y)
  | solve | apply _root_.matrix_trace_representation_adjoint_eq <;> assumption
  | solve | symm; apply _root_.matrix_trace_representation_adjoint_eq <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_b24a15eedb0931c47984954a
