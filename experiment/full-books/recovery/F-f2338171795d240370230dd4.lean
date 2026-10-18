import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f2338171795d240370230dd4

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

variable {n : ℕ}

/- Theorem 7.9 is `source-facing` in the Chapter 7 symmetry API. The relevant owner declarations
are Chapter 7's `IsSymmetricFunction` for symmetry under a family of orthogonal matrices and
Chapter 4's `conjugate_function` for Fenchel conjugates. The owner abstraction stays on the
textbook coordinate model `ℝ^n`, with orthogonal matrices acting by `mulVec`. -/

/-  Helper for Theorem 7.9: moving an orthogonal matrix from the second dot-product input to the
first input amounts to applying the matrix itself. -/

private lemma recovered_0
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (y z : Fin n → ℝ) :
    dotProduct y ((A : Matrix (Fin n) (Fin n) ℝ).transpose.mulVec z) =
      dotProduct (A • y) z := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.dotProduct_transpose_mulVec_eq_dotProduct_smul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.dotProduct_transpose_mulVec_eq_dotProduct_smul") (A := A) (y := y) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.dotProduct_transpose_mulVec_eq_dotProduct_smul") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (z : Fin n → ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).mulVec
        ((A : Matrix (Fin n) (Fin n) ℝ).transpose.mulVec z) = z := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.orthogonal_mulVec_transpose_mulVec")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.orthogonal_mulVec_transpose_mulVec") (A := A) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.orthogonal_mulVec_transpose_mulVec") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    ((A : Matrix (Fin n) (Fin n) ℝ).transpose).mulVec
        ((A : Matrix (Fin n) (Fin n) ℝ).mulVec x) = x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.theorem7_9_orthogonal_transpose_mulVec_mulVec")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.theorem7_9_orthogonal_transpose_mulVec_mulVec") (A := A) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.theorem7_9_orthogonal_transpose_mulVec_mulVec") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : (Fin n → ℝ) → EReal)
    (y : Fin n → ℝ) :
    Set.range
        (fun x : Fin n → ℝ ↦
          (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) - f (A • x)) =
      Set.range
        (fun z : Fin n → ℝ ↦
          (((dotProductEquiv ℝ (Fin n) (A • y)) z : ℝ) : EReal) - f z) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.conjugate_integrand_range_precompose_orthogonal_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.conjugate_integrand_range_precompose_orthogonal_eq") (A := A) (f := f) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9.0.conjugate_integrand_range_precompose_orthogonal_eq") <;> assumption

#print axioms recovered_3

lemma recovered_4
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : (Fin n → ℝ) → EReal)
    (y : Fin n → ℝ) :
    conjugate_function (fun x : Fin n → ℝ ↦ f (A • x))
        (dotProductEquiv ℝ (Fin n) y) =
      conjugate_function f (dotProductEquiv ℝ (Fin n) (A • y)) := by
  first
  | exact _root_.theorem7_9_conjugate_function_precompose_orthogonal_eq
  | exact _root_.theorem7_9_conjugate_function_precompose_orthogonal_eq (A := A) (f := f) (y := y)
  | solve | apply _root_.theorem7_9_conjugate_function_precompose_orthogonal_eq <;> assumption

#print axioms recovered_4

theorem recovered_5
    (𝒜 : Set (Matrix.orthogonalGroup (Fin n) ℝ)) (f : (Fin n → ℝ) → EReal)
    (hf : IsSymmetricFunction 𝒜 f) :
    ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, A ∈ 𝒜 →
      ∀ y : Fin n → ℝ,
        conjugate_function f (dotProductEquiv ℝ (Fin n) (A • y)) =
          conjugate_function f (dotProductEquiv ℝ (Fin n) y) := by
  first
  | exact _root_.conjugate_function_eq_conjugate_function_orthogonal_mulVec
  | exact _root_.conjugate_function_eq_conjugate_function_orthogonal_mulVec (𝒜 := 𝒜) (f := f) (hf := hf)
  | solve | apply _root_.conjugate_function_eq_conjugate_function_orthogonal_mulVec <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_f2338171795d240370230dd4
