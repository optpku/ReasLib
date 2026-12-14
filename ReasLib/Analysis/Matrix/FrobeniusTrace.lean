import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Trace estimates and invariance of the Frobenius norm. -/

set_option autoImplicit false
namespace Matrix
open Finset RCLike WithLp
open scoped Matrix.Norms.Frobenius ComplexConjugate
variable {m n : Type*} [Fintype m] [Fintype n] {𝕜 : Type*} [RCLike 𝕜]
  {X : Matrix m n 𝕜} {Y : Matrix n m 𝕜} {ρ σ : ℝ}

/-- Squared Frobenius norm as a sum over the entries of a rectangular matrix. -/
lemma frobenius_norm_sq_eq_sum {E : Type*} [SeminormedAddCommGroup E] {X : Matrix m n E} :
    ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp [frobenius_norm_def, ↓← Real.sqrt_eq_rpow]
  apply Real.sq_sqrt
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The trace pairing is bounded by the product of the Frobenius norms. -/
lemma norm_trace_mul_le_frobenius (X : Matrix m n 𝕜) (Y : Matrix n m 𝕜) :
    ‖(X * Y).trace‖ ≤ ‖X‖ * ‖Y‖ :=
  ((innerSL 𝕜 (toLp 2 (toLp 2 <| Xᴴ ·))).le_of_opNorm_le_of_le (x := toLp ..)
    (by simp; exact (frobenius_norm_conjTranspose X).le) le_rfl).trans'
      (by simp [↓X.trace_mul_comm, inner, trace, mul_apply])

/-- The trace pairing bound with separate upper bounds for the two norms. -/
lemma norm_trace_mul_le (a : ‖X‖ ≤ ρ := by rfl) (b : ‖Y‖ ≤ σ := by rfl) :
    ‖(X * Y).trace‖ ≤ ρ * σ :=
  (norm_trace_mul_le_frobenius X Y).trans (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a))

/-- The trace of the Gram matrix is the squared Frobenius norm. -/
lemma trace_star_mul_self_eq_norm_sq : (Xᴴ * X).trace = ((‖X‖ ^ 2 : ℝ) : 𝕜) :=
  sum_comm.trans (by simp [frobenius_norm_sq_eq_sum, RCLike.conj_mul])

/-- Left multiplication by a matrix with orthonormal columns preserves the Frobenius norm. -/
lemma frobenius_norm_mul_of_conjTranspose_mul_self [DecidableEq n] (h : Xᴴ * X = 1)
    {k : Type*} [Fintype k] (Y : Matrix n k 𝕜) : ‖X * Y‖ = ‖Y‖ := by
  rw [← sq_eq_sq₀, ← RCLike.ofReal_inj (K := 𝕜)] <;> simp [↓← trace_star_mul_self_eq_norm_sq]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X Y, h, Matrix.one_mul]


end Matrix
