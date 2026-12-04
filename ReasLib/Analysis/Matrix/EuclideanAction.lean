/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup

/-!
# Matrix actions on Euclidean space

The `Matrix.toEuclideanLin` formulas relate matrix multiplication to
composition and transpose to the adjoint identity over the reals.
Orthogonal and unitary matrices act isometrically. For diagonal matrices,
the squared output norm is a weighted sum of squared coordinates,
which gives norm bounds and supports the Gram matrix identities.

The module also gives formulas for quadratic forms and scalar shifts,
shows that injectivity makes the real Gram matrix positive definite,
and bounds the Euclidean operator norm of a rank-one projector
complement by one.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002),
  Chapters 1 and 2.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapters 1 and 7.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapters 1, 3, 5, and 7.
-/

public section

open scoped Matrix

namespace Matrix

universe u

variable {n : Type u}

/-- Applying two composable real matrices to a Euclidean vector agrees with applying their product. -/
theorem toEuclideanLin_mul_apply
    {m o : Type*} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) (x : EuclideanSpace ℝ o) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) =
      Matrix.toEuclideanLin (A * B) x := by
  simpa only [toEuclideanLin, LinearMap.comp_apply] using
    (congrArg (fun f : EuclideanSpace ℝ o →ₗ[ℝ] EuclideanSpace ℝ m => f x)
      (toLpLin_mul_same (p := 2) A B)).symm

/-- Moving a real matrix action from the right input of a Euclidean dot product to the left
input replaces the matrix by its transpose. -/
theorem dotProduct_toEuclideanLin_eq_transpose
    {m : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    dotProduct x (A.toEuclideanLin y) = dotProduct ((Aᵀ).toEuclideanLin x) y := by
  change dotProduct x.ofLp (A *ᵥ y.ofLp) = dotProduct (Aᵀ *ᵥ x.ofLp) y.ofLp
  rw [dotProduct_comm (Aᵀ *ᵥ x.ofLp) y.ofLp]
  exact (dotProduct_transpose_mulVec A y.ofLp x.ofLp).symm

/-- For a real matrix with finite row and column index types, moving its action from the
left input of the standard Euclidean inner product to the right replaces it by its transpose. -/
theorem inner_toEuclideanLin_eq_inner_transpose
    {m : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    inner ℝ (A.toEuclideanLin x) y = inner ℝ x ((Aᵀ).toEuclideanLin y) := by
  have hAdj : A.toEuclideanLin.adjoint = (Aᵀ).toEuclideanLin := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [← hAdj]
  exact (A.toEuclideanLin.adjoint_inner_right x y).symm

/-- The Euclidean quadratic form of a real matrix action is the coordinate quadratic
form `xᵀ A x`. -/
theorem inner_toEuclideanLin_eq_dotProduct_mulVec
    [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    inner ℝ x (A.toEuclideanLin x) = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin]
  simp [dotProduct_comm]

/-- A square real matrix with unit determinant sends only the zero Euclidean vector to zero. -/
theorem eq_zero_of_toEuclideanLin_eq_zero
    [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA_det : IsUnit A.det) {x : EuclideanSpace ℝ n}
    (hx : A.toEuclideanLin x = 0) :
    x = 0 := by
  have hMul : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hA_det)
  apply WithLp.ofLp_injective
  apply hMul
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrArg (fun v : EuclideanSpace ℝ n => WithLp.ofLp v) hx

/-- If `fTrue = (Kᵀ * K).toEuclideanLin w`, the transpose source condition holds
with witness `K.toEuclideanLin w`. -/
theorem eq_transpose_apply_of_eq_gramian_apply
    [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (fTrue w : EuclideanSpace ℝ n)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w) :
    fTrue = (Kᵀ).toEuclideanLin (K.toEuclideanLin w) := by
  rwa [toEuclideanLin_mul_apply]

/-- An orthogonal matrix preserves the squared Euclidean norm of each vector it acts on. -/
theorem toEuclideanLin_norm_sq_eq_of_orthogonal
    [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  -- Expand both norms into coordinate sums and move one copy of `V` across the dot product.
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  calc
    ∑ i, (V *ᵥ x.ofLp) i ^ 2 = (V *ᵥ x.ofLp) ⬝ᵥ (V *ᵥ x.ofLp) := by
          simp [dotProduct, pow_two]
    _ =
        x.ofLp ⬝ᵥ (Vᵀ *ᵥ (V *ᵥ x.ofLp)) := by
          rw [Matrix.dotProduct_transpose_mulVec]
    _ = x.ofLp ⬝ᵥ x.ofLp := by
      simpa [Matrix.mulVec_mulVec, hVtV]
    _ = ∑ i, x.ofLp i ^ 2 := by
      simp [dotProduct, pow_two]

/-- Applying a real orthogonal matrix to a Euclidean vector preserves its norm. -/
theorem toEuclideanLin_norm_eq_of_orthogonal
    [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A ∈ Matrix.orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ = ‖x‖ := by
  have hsq := toEuclideanLin_norm_sq_eq_of_orthogonal A hA x
  exact le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.ge)

/-- If `Qᵀ * Q = 1`, the real matrix `Q` preserves the norm of every Euclidean vector. -/
theorem toEuclideanLin_norm_eq_of_transpose_mul_self
    [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (hQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin Q x‖ = ‖x‖ := by
  exact toEuclideanLin_norm_eq_of_orthogonal Q ((Matrix.mem_orthogonalGroup_iff' n ℝ).2 hQ) x

/-- The squared Euclidean norm of a vector acted on by a diagonal matrix is the sum
of the squared coordinates weighted by the squared diagonal entries. -/
theorem toEuclideanLin_diagonal_norm_sq
    [Fintype n] [DecidableEq n]
    (a : n → ℝ) (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin (Matrix.diagonal a) x‖ ^ 2 =
      ∑ i, (a i) ^ 2 * (x i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_diagonal, mul_pow]

/-- If every diagonal coefficient of `Matrix.diagonal c` has square at most `α ^ 2`,
its action on `x` has squared norm at most `α ^ 2 * ‖x‖ ^ 2`. -/
theorem toEuclideanLin_diagonal_norm_sq_le
    [Fintype n] [DecidableEq n]
    (c : n → ℝ) (x : EuclideanSpace ℝ n) {α : ℝ}
    (hbound : ∀ i, (c i) ^ 2 ≤ α ^ 2) :
    ‖Matrix.toEuclideanLin (Matrix.diagonal c) x‖ ^ 2 ≤ α ^ 2 * ‖x‖ ^ 2 := by
  -- Reduce the diagonal operator norm estimate to a coordinatewise sum inequality.
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_diagonal]
  calc
    ∑ i, (c i * x.ofLp i) ^ 2 ≤ ∑ i, (α ^ 2 * (x.ofLp i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg (x.ofLp i))
    _ = α ^ 2 * ∑ i, (x.ofLp i) ^ 2 := by
      rw [← Finset.mul_sum]

/-- If the absolute values of the diagonal entries are bounded by `C ≥ 0`,
the norm of the diagonal action on `x` is at most `C * ‖x‖`. -/
theorem toEuclideanLin_diagonal_norm_le
    [Fintype n] [DecidableEq n]
    (a : n → ℝ) (C : ℝ) (x : EuclideanSpace ℝ n)
    (hC_nonneg : 0 ≤ C)
    (hC : ∀ i, |a i| ≤ C) :
    ‖Matrix.toEuclideanLin (Matrix.diagonal a) x‖ ≤ C * ‖x‖ := by
  have hsq :=
    toEuclideanLin_diagonal_norm_sq_le a x (α := C) fun i ↦ by
      have hi := hC i
      rw [← sq_abs (a i)]
      exact (sq_le_sq₀ (abs_nonneg _) hC_nonneg).2 hi
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg x))).1
  simpa only [mul_pow] using hsq

/-- If `K = U * Matrix.diagonal s * Vᵀ` and `U` is orthogonal, the Gramian `Kᵀ * K`
is `V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ`. -/
theorem transpose_mul_self_eq_svd_sq
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    Kᵀ * K = V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ := by
  rw [hK]
  exact Matrix.transpose_mul_self_orthogonal_diagonal (U := V) (V := U) s hU

/-- Applying the transpose of an orthogonal matrix and then the matrix recovers the original vector. -/
theorem toEuclideanLin_apply_transpose_of_orthogonal
    [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᵀ x) = x := by
  have hVVt : V * Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := n) (R := ℝ) (A := V)).1 hV
  -- Collapse the orthogonal pair into the identity matrix before simplifying the action.
  calc
    Matrix.toEuclideanLin V (Matrix.toEuclideanLin Vᵀ x) =
        Matrix.toEuclideanLin (V * Vᵀ) x := by
          simpa using (toEuclideanLin_mul_apply V Vᵀ x)
    _ = x := by
      rw [hVVt]
      simp [Matrix.toEuclideanLin]

/-- Applying an orthogonal matrix and then its transpose recovers the original vector. -/
theorem toEuclideanLin_transpose_apply_of_orthogonal
    [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin Vᵀ (Matrix.toEuclideanLin V x) = x := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  -- Collapse the transposed orthogonal pair into the identity matrix before simplifying.
  calc
    Matrix.toEuclideanLin Vᵀ (Matrix.toEuclideanLin V x) =
        Matrix.toEuclideanLin (Vᵀ * V) x := by
          simpa using (toEuclideanLin_mul_apply Vᵀ V x)
    _ = x := by
      rw [hVtV]
      simp [Matrix.toEuclideanLin]

/-- The rank-one matrix `ggᵀ` contributes exactly the square
of `⟪g, z⟫`. -/
protected lemma vecMulVec_quadratic {n : ℕ}
    (g z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((Matrix.vecMulVec g g).toEuclideanLin z) z = (inner ℝ g z) ^ (2 : ℕ) := by
  have hmul : ((Matrix.vecMulVec g g).toEuclideanLin z).ofLp = (inner ℝ g z) • g.ofLp := by
    have hinner : inner ℝ g z = g.ofLp ⬝ᵥ z.ofLp := by
      have hraw := EuclideanSpace.inner_eq_star_dotProduct g z
      simpa [dotProduct_comm] using hraw
    simp [Matrix.ofLp_toLpLin, Matrix.vecMulVec_mulVec, hinner]
  have hin : ((Matrix.vecMulVec g g).toEuclideanLin z) = (inner ℝ g z) • g := by
    ext i
    simpa using congrArg (fun v : Fin n → ℝ ↦ v i) hmul
  -- Rewrite the rank-one action as a scalar multiple of `g` and collapse the pairing.
  calc
    inner ℝ ((Matrix.vecMulVec g g).toEuclideanLin z) z = inner ℝ ((inner ℝ g z) • g) z := by
      rw [hin]
    _ = (inner ℝ g z) * inner ℝ g z := by
      simp [real_inner_smul_left]
    _ = (inner ℝ g z) ^ (2 : ℕ) := by
      ring

end Matrix
