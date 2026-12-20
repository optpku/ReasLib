/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ReasLib.Analysis.InnerProductSpace.HilbertSchmidt

/-! Trace estimates and invariance of the Frobenius norm. -/

set_option autoImplicit false

public section

/-- The trace pairing is the sum of entrywise products, also for rectangular
matrices over a semiring. -/
theorem trace_transpose_mul_eq_sum_entrywise_mul
    {ι κ R : Type*} [Fintype ι] [Fintype κ] [NonUnitalNonAssocSemiring R]
    (A B : Matrix ι κ R) :
    Matrix.trace (A.transpose * B) = ∑ i, ∑ j, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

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

/-- Sum the Euclidean energies of the columns. -/
lemma frobenius_norm_sq_eq_sum_norm_col_sq (X : Matrix m n 𝕜) :
    ‖X‖ ^ 2 = ∑ j, ‖toLp 2 (X.col j)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, sum_comm]
  exact sum_congr rfl fun j _ => (EuclideanSpace.norm_sq_eq (toLp 2 (X.col j))).symm

/-- A uniform bound on entries costs only the square root of the number of entries. -/
lemma frobenius_norm_le_sqrt_card_mul_of_apply {E : Type*} [SeminormedAddCommGroup E]
    {A : Matrix m n E} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A‖ ≤ Real.sqrt (Fintype.card m * (Fintype.card n : ℝ)) * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp ?_
  rw [frobenius_norm_sq_eq_sum, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  simpa using (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i j) 2)

/-- A matrix supported at one entry has the norm of that entry. -/
lemma frobenius_norm_single {E : Type*} [SeminormedAddCommGroup E]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) (c : E) :
    ‖single i j c‖ = ‖c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [frobenius_norm_sq_eq_sum, single_apply, ite_and, apply_ite]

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

/-- Matrix trace realizes the Hilbert–Schmidt pairing in Euclidean coordinates. -/
theorem hilbertSchmidtInner_toEuclideanLin [DecidableEq n] (A B : Matrix m n 𝕜) :
    ContinuousLinearMap.hilbertSchmidtInner A.toEuclideanLin.toContinuousLinearMap
      B.toEuclideanLin.toContinuousLinearMap = (Aᴴ * B).trace := by
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum (EuclideanSpace.basisFun n 𝕜), trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol (C : Matrix m n 𝕜) :
      C.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.basisFun n 𝕜 j) =
        toLp 2 (C.col j) := by
    rw [EuclideanSpace.basisFun_apply]
    change toLp 2 (C *ᵥ Pi.single j 1) = _
    rw [mulVec_single_one]
  rw [hcol, hcol]
  exact inner_matrix_col_col A B j j

/-- The Euclidean representative of a matrix has Hilbert–Schmidt norm equal
to its Frobenius norm, for real and complex matrices of arbitrary shape. -/
theorem frobenius_norm_sq_eq_re_hilbertSchmidtInner [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = RCLike.re (ContinuousLinearMap.hilbertSchmidtInner
      A.toEuclideanLin.toContinuousLinearMap A.toEuclideanLin.toContinuousLinearMap) := by
  rw [hilbertSchmidtInner_toEuclideanLin, trace_star_mul_self_eq_norm_sq, RCLike.ofReal_re]

/-- Complex form for rewriting a real norm cast with `Complex.ofReal`. -/
lemma trace_conjTranspose_mul_self_complex (B : Matrix m n ℂ) :
    (Bᴴ * B).trace = ↑(‖B‖ ^ 2) :=
  trace_star_mul_self_eq_norm_sq

/-- Left multiplication by a matrix with orthonormal columns preserves the Frobenius norm. -/
lemma frobenius_norm_mul_of_conjTranspose_mul_self [DecidableEq n] (h : Xᴴ * X = 1)
    {k : Type*} [Fintype k] (Y : Matrix n k 𝕜) : ‖X * Y‖ = ‖Y‖ := by
  rw [← sq_eq_sq₀, ← RCLike.ofReal_inj (K := 𝕜)] <;> simp [↓← trace_star_mul_self_eq_norm_sq]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X Y, h, Matrix.one_mul]

/-- Orthogonal changes of basis preserve the norm of a real matrix.
Only the identity on the columns of the change-of-basis matrix is needed. -/
lemma frobenius_norm_orthogonal_conj [DecidableEq n] {O : Matrix n n ℝ}
    (h : Oᵀ * O = 1) (A : Matrix n n ℝ) : ‖O * A * Oᵀ‖ = ‖A‖ := by
  have hO : Oᴴ * O = 1 := by simpa using h
  rw [← frobenius_norm_transpose (O * A * Oᵀ), transpose_mul, transpose_transpose,
    frobenius_norm_mul_of_conjTranspose_mul_self hO, frobenius_norm_transpose,
    frobenius_norm_mul_of_conjTranspose_mul_self hO]

end Matrix
