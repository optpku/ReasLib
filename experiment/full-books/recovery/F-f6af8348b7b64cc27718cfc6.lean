import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f6af8348b7b64cc27718cfc6

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open WithLp (ofLp toLp)
open scoped MatrixOrder RealInnerProductSpace

noncomputable section

section

variable {n : ℕ}

local notation "X" => Fin n → ℝ

/- Proposition 5.11 is `source-facing`: it specializes the Chapter 4 quadratic owner
`quadratic_affine_function_on_lp p A b c` to the canonical `ℓ₂` model of `ℝ^n` by taking
`p = 2`, and studies strong convexity for a symmetric quadratic form. The canonical matrix-side
owner abstractions are `Matrix.PosSemidef`, `Matrix.PosDef`, and the ordered Hermitian
spectrum. -/

-- Semantic recall: mathlib exposes `StrongConvexOn` and `strongConvexOn_iff_convex`; the
-- `ℓ₂` quadratic owner itself is already Proposition 5.1's specialization
-- `quadratic_affine_function_on_lp (2 : ENNReal)`.

recall quadratic_affine_function_on_lp

-- Semantic recall: local precedent `hessian_max_eigenvalue` and mathlib's
-- `Matrix.IsHermitian.eigenvalues₀_antitone` use the canonical descending Hermitian spectrum, so
-- index `0` is `λ_max` and, when `n > 0`, index `⊤` is `λ_min`.
/-  The smallest eigenvalue of a real symmetric `n × n` matrix, using the canonical descending
Hermitian spectrum endpoint `⊤` when `n > 0`. -/

noncomputable def recovered_0 (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hn : 0 < n) : ℝ :=
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let hHerm : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  hHerm.eigenvalues₀ ⊤

/-  Companion bridge: a positive-definite real matrix is symmetric, so the source-facing
`symmetric_matrix_min_eigenvalue` applies without an extra symmetry hypothesis. -/

example : @recovered_0 = @_root_.symmetric_matrix_min_eigenvalue := rfl
#print axioms recovered_0

theorem Matrix.PosDef.recovered_1 {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : A.IsSymm := by
  first
  | exact _root_.Matrix.PosDef.isSymm
  | exact _root_.Matrix.PosDef.isSymm (A := A) (hA := hA)
  | solve | apply _root_.Matrix.PosDef.isSymm <;> assumption

#print axioms Matrix.PosDef.recovered_1

private theorem recovered_2
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : A.IsHermitian := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.matrixIsHermitianOfIsSymmReal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.matrixIsHermitianOfIsSymmReal") (A := A) (hA := hA)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.matrixIsHermitianOfIsSymmReal") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (A : Matrix (Fin n) (Fin n) ℝ) (b : X) (c σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadratic_affine_function_on_lp (2 : ENNReal) A b c x - σ / 2 * ‖x‖ ^ (2 : ℕ) =
      quadratic_affine_function_on_lp (2 : ENNReal) (A - σ • 1) b c x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2SubHalfSigmaNormSq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2SubHalfSigmaNormSq") (A := A) (b := b) (c := c) (σ := σ) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2SubHalfSigmaNormSq") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (b : X) (c α β : ℝ)
    (hab : α + β = 1) (x y : EuclideanSpace ℝ (Fin n)) :
    α * quadratic_affine_function_on_lp (2 : ENNReal) A b c x +
        β * quadratic_affine_function_on_lp (2 : ENNReal) A b c y -
        quadratic_affine_function_on_lp (2 : ENNReal) A b c (α • x + β • y) =
      (α * β / 2) * dotProduct (x - y).ofLp (A *ᵥ (x - y).ofLp) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2Gap")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2Gap") (A := A) (hA := hA) (b := b) (c := c) (α := α) (β := β) (hab := hab) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2Gap") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (b : X) (c : ℝ) :
    ConvexOn ℝ Set.univ (quadratic_affine_function_on_lp (2 : ENNReal) A b c) ↔ A.PosSemidef := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2ConvexOn_iff_posSemidef")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2ConvexOn_iff_posSemidef") (A := A) (hA := hA) (b := b) (c := c)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.quadraticAffineFunctionOnL2ConvexOn_iff_posSemidef") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hn : 0 < n) (σ : ℝ) :
    σ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ A ↔ σ ≤ symmetric_matrix_min_eigenvalue A hA hn := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.scalarMatrixLe_iff_le_symmetricMatrixMinEigenvalue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.scalarMatrixLe_iff_le_symmetricMatrixMinEigenvalue") (A := A) (hA := hA) (hn := hn) (σ := σ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.scalarMatrixLe_iff_le_symmetricMatrixMinEigenvalue") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Subsingleton E]
    (σ : ℝ) (f : E → ℝ) : StrongConvexOn Set.univ σ f := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.strongConvexOn_univ_of_subsingleton")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.strongConvexOn_univ_of_subsingleton") (E := E) (σ := σ) (f := f)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.strongConvexOn_univ_of_subsingleton") <;> assumption

#print axioms recovered_7

private theorem recovered_8
    (A : Matrix (Fin n) (Fin n) ℝ) (b : X) (c : ℝ) (hn : ¬ 0 < n) :
    (∃ σ : ℝ, 0 < σ ∧
      StrongConvexOn Set.univ σ (quadratic_affine_function_on_lp (2 : ENNReal) A b c)) ↔
      A.PosDef := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.subsingletonQuadraticStrongConvexExists_iff_posDef")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.subsingletonQuadraticStrongConvexExists_iff_posDef") (A := A) (b := b) (c := c) (hn := hn)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_11.0.subsingletonQuadraticStrongConvexExists_iff_posDef") <;> assumption

#print axioms recovered_8

theorem recovered_9
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (b : X) (c σ : ℝ) :
    StrongConvexOn Set.univ σ (quadratic_affine_function_on_lp (2 : ENNReal) A b c) ↔
      (A - σ • 1).PosSemidef := by
  first
  | exact _root_.quadratic_affine_function_on_l2_strongConvexOn_iff_posSemidef_shift
  | exact _root_.quadratic_affine_function_on_l2_strongConvexOn_iff_posSemidef_shift (A := A) (hA := hA) (b := b) (c := c) (σ := σ)
  | solve | apply _root_.quadratic_affine_function_on_l2_strongConvexOn_iff_posSemidef_shift <;> assumption

#print axioms recovered_9

theorem recovered_10
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hn : 0 < n) (b : X) (c σ : ℝ) :
    StrongConvexOn Set.univ σ (quadratic_affine_function_on_lp (2 : ENNReal) A b c) ↔
      σ ≤ symmetric_matrix_min_eigenvalue A hA hn := by
  first
  | exact _root_.quadratic_affine_function_on_l2_strongConvexOn_iff_le_min_eigenvalue
  | exact _root_.quadratic_affine_function_on_l2_strongConvexOn_iff_le_min_eigenvalue (A := A) (hA := hA) (hn := hn) (b := b) (c := c) (σ := σ)
  | solve | apply _root_.quadratic_affine_function_on_l2_strongConvexOn_iff_le_min_eigenvalue <;> assumption

#print axioms recovered_10

theorem recovered_11
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (b : X) (c : ℝ) :
    (∃ σ : ℝ, 0 < σ ∧
      StrongConvexOn Set.univ σ (quadratic_affine_function_on_lp (2 : ENNReal) A b c)) ↔
      A.PosDef := by
  first
  | exact _root_.quadratic_affine_function_on_l2_exists_pos_strongConvexOn_iff_posDef
  | exact _root_.quadratic_affine_function_on_l2_exists_pos_strongConvexOn_iff_posDef (A := A) (hA := hA) (b := b) (c := c)
  | solve | apply _root_.quadratic_affine_function_on_l2_exists_pos_strongConvexOn_iff_posDef <;> assumption

#print axioms recovered_11

theorem recovered_12
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) (hApos : A.PosDef) (b : X) (c : ℝ) :
    IsGreatest
      {σ : ℝ | 0 < σ ∧
        StrongConvexOn Set.univ σ (quadratic_affine_function_on_lp (2 : ENNReal) A b c)}
      (symmetric_matrix_min_eigenvalue A hApos.isSymm hn) := by
  first
  | exact _root_.symmetric_matrix_min_eigenvalue_isGreatest_strongConvexity_parameter
  | exact _root_.symmetric_matrix_min_eigenvalue_isGreatest_strongConvexity_parameter (A := A) (hn := hn) (hApos := hApos) (b := b) (c := c)
  | solve | apply _root_.symmetric_matrix_min_eigenvalue_isGreatest_strongConvexity_parameter <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_f6af8348b7b64cc27718cfc6
