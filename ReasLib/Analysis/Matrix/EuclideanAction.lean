/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Integration reference: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu, ReasBook
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Matrix actions on Euclidean space

The `Matrix.toEuclideanLin` formulas relate matrix multiplication to
composition and transpose to the adjoint identity over the reals.
Orthogonal and unitary matrices act isometrically. For diagonal matrices,
the squared output norm is a weighted sum of squared coordinates,
which gives norm bounds. Over real or complex scalars, Euclidean actions
carry the two Gram products to adjoint compositions and conjugated outer
products to rank-one operators.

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

/-- The inverse action of a unit real matrix undoes its Euclidean continuous linear action. -/
protected theorem toEuclideanLin_inv_toEuclideanCLM_apply
    [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A) (v : EuclideanSpace ℝ n) :
    (A⁻¹).toEuclideanLin (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A v) = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  change (A⁻¹).toEuclideanLin
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) v) = v
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul A hdet, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply]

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

/-- In an orthogonal SVD, the Gramian source condition acts in the right singular
coordinates by multiplying each coordinate of the witness by `s i ^ 2`. -/
theorem toEuclideanLin_gramian_in_right_coordinates
    [Fintype n] [DecidableEq n]
    (K U V : Matrix n n ℝ) (s : n → ℝ)
    (fTrue w : EuclideanSpace ℝ n)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (h_source : fTrue = (Kᵀ * K).toEuclideanLin w) :
    Matrix.toEuclideanLin Vᵀ fTrue =
      Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2))
        (Matrix.toEuclideanLin Vᵀ w) := by
  -- Rewrite the Gramian through the right-singular basis before canceling the outer `V`.
  rw [h_source, Matrix.transpose_mul_self_eq_svd_sq K U V s hU hK]
  calc
    Matrix.toEuclideanLin Vᵀ
        (Matrix.toEuclideanLin (V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) w) =
      Matrix.toEuclideanLin Vᵀ
        (Matrix.toEuclideanLin V
          (Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) w)) := by
            congr 1
            symm
            simpa [Matrix.mul_assoc] using
              (Matrix.toEuclideanLin_mul_apply V
                (Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) w)
    _ = Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) w := by
          exact Matrix.toEuclideanLin_transpose_apply_of_orthogonal V hV _
    _ = Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ s i ^ 2))
          (Matrix.toEuclideanLin Vᵀ w) := by
            symm
            simpa [Matrix.mul_assoc] using
              (Matrix.toEuclideanLin_mul_apply (Matrix.diagonal (fun i ↦ s i ^ 2)) Vᵀ w)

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

section

variable [Fintype n] [DecidableEq n]

/-- Shifting `A` by `c • 1` acts on vectors as subtracting `c • f`. -/
theorem lowerShift_toEuclideanLin_apply (A : Matrix n n ℝ) (c : ℝ) (f : EuclideanSpace ℝ n) :
    (A - c • (1 : Matrix n n ℝ)).toEuclideanLin f = A.toEuclideanLin f - c • f := by
  simp only [Matrix.toEuclideanLin, map_sub, map_smul, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]

/-- The shift `c • 1 - A` acts on vectors as `c • f - A f`. -/
theorem upperShift_toEuclideanLin_apply (A : Matrix n n ℝ) (c : ℝ) (f : EuclideanSpace ℝ n) :
    (c • (1 : Matrix n n ℝ) - A).toEuclideanLin f = c • f - A.toEuclideanLin f := by
  simp only [Matrix.toEuclideanLin, map_sub, map_smul, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
/-- For a symmetric real matrix, the sandwich `B (u uᵀ) B` is the self outer product of `B u`. -/
theorem IsSymm.mul_vecMulVec_self_mul {B : Matrix n n ℝ} (hB : B.IsSymm)
    (u : EuclideanSpace ℝ n) :
    B * vecMulVec u u * B = vecMulVec (B.toEuclideanLin u) (B.toEuclideanLin u) := by
  have hrow : vecMul u B = B.mulVec u := by
    simpa only [hB.eq] using vecMul_transpose B u
  simp only [mul_vecMulVec, vecMulVec_mul, hrow, toEuclideanLin, toLpLin_apply,
    WithLp.ofLp_toLp]


end

/-- Evaluating the quadratic form of a real matrix on a standard basis vector gives the
corresponding diagonal entry. -/
theorem inner_toEuclideanLin_basisFun_eq_diag
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (i : n) :
    inner ℝ (A.toEuclideanLin (EuclideanSpace.basisFun n ℝ i))
      (EuclideanSpace.basisFun n ℝ i) = A i i := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct_mulVec,
    Matrix.dotProduct_mulVec, EuclideanSpace.basisFun_apply]
  simp [PiLp.ofLp_single, Matrix.single_vecMul]

/-- The quadratic form of a real diagonal matrix is the sum of squared coordinates
weighted by its diagonal entries. -/
theorem inner_toEuclideanLin_diagonal_eq_sum
    [Fintype n] [DecidableEq n] (d : n → ℝ) (u : EuclideanSpace ℝ n) :
    inner ℝ ((Matrix.diagonal d).toEuclideanLin u) u =
      ∑ i, d i * (u.ofLp i) ^ 2 := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Lower and upper bounds on the entries of a real diagonal matrix bound its quadratic
form by those constants times the squared Euclidean norm. -/
theorem inner_toEuclideanLin_diagonal_bounds
    [Fintype n] [DecidableEq n] (d : n → ℝ) (α β : ℝ)
    (hdb : ∀ i, α ≤ d i ∧ d i ≤ β) (u : EuclideanSpace ℝ n) :
    α * ‖u‖ ^ 2 ≤ inner ℝ ((Matrix.diagonal d).toEuclideanLin u) u ∧
      inner ℝ ((Matrix.diagonal d).toEuclideanLin u) u ≤ β * ‖u‖ ^ 2 := by
  rw [inner_toEuclideanLin_diagonal_eq_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
    Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdb i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdb i).2 (sq_nonneg _)⟩

/-- A complex unitary matrix applied after its conjugate transpose fixes every Euclidean vector. -/
theorem toEuclideanLin_mul_conjTranspose_apply_of_mem_unitaryGroup {n : Type} [Fintype n]
    (U : Matrix n n ℂ) (hU : open Classical in U ∈ unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    open Classical in U.toEuclideanLin ((Uᴴ).toEuclideanLin x) = x := by
  classical
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  change ((toEuclideanLin U).comp (toEuclideanLin Uᴴ)) x = x
  rw [← toLpLin_mul_same (p := 2), hUU, toLpLin_one, LinearMap.id_apply]

/-- The conjugate transpose of a complex unitary matrix undoes its Euclidean action. -/
theorem conjTranspose_toEuclideanLin_apply_of_mem_unitaryGroup {n : Type} [Fintype n]
    (U : Matrix n n ℂ) (hU : open Classical in U ∈ unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    open Classical in (Uᴴ).toEuclideanLin (U.toEuclideanLin x) = x := by
  classical
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  change ((toEuclideanLin Uᴴ).comp (toEuclideanLin U)) x = x
  rw [← toLpLin_mul_same (p := 2), hUU, toLpLin_one, LinearMap.id_apply]

/-- A complex unitary matrix acts isometrically on Euclidean space. -/
theorem toEuclideanLin_isometry_of_mem_unitaryGroup {n : Type} [Fintype n]
    (V : Matrix n n ℂ) (hV : open Classical in V ∈ unitaryGroup n ℂ) :
    open Classical in Isometry (Matrix.toEuclideanLin V) := by
  classical
  have hinner (x y : EuclideanSpace ℂ n) :
      inner ℂ (V.toEuclideanLin x) (V.toEuclideanLin y) = inner ℂ x y := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_toEuclideanLin_apply_of_mem_unitaryGroup V hV]
  exact (V.toEuclideanLin.isometryOfInner hinner).isometry

/-- Injectivity of the Euclidean action of a real matrix implies injectivity of its
coordinate matrix-vector multiplication. -/
theorem mulVec_injective_of_toEuclideanLin_injective
    {m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : Function.Injective A.toEuclideanLin) :
    Function.Injective A.mulVec := by
  intro x y hxy
  have hxy' : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin (WithLp.toLp 2 y) := by
    simpa only [toEuclideanLin, toLpLin_toLp, toLin'_apply] using
      congrArg (WithLp.toLp 2) hxy
  exact WithLp.toLp_injective 2 (hA hxy')

/-- The Gram matrix of a real matrix with injective Euclidean action is positive definite. -/
theorem posDef_transpose_mul_self_of_injective
    {m : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : Function.Injective A.toEuclideanLin) :
    (Aᵀ * A).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self A (mulVec_injective_of_toEuclideanLin_injective A hA)

/-- A coordinate solution of the unit matrix system `A s = -g` is the negative
of the Euclidean inverse action of `A` on `g`. -/
theorem eq_neg_inv_toEuclideanLin_of_mulVec_eq
    [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (g s : EuclideanSpace ℝ n) (hA : IsUnit A)
    (hs : A.mulVec s.ofLp = -g.ofLp) :
    s = -(A⁻¹).toEuclideanLin g := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hinv : A⁻¹.mulVec (-g.ofLp) = s.ofLp := by
    rw [← hs, mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]
  apply WithLp.ofLp_injective 2
  simpa only [mulVec_neg, WithLp.ofLp_neg, ofLp_toLpLin, toLin'_apply] using hinv.symm

section

open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

/-- The rank-one projector complement subtracts the component of `z` along `s`. -/
private lemma rankOneProjectorComplement_apply
    (s z : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
        ((1 : Matrix (Fin d) (Fin d) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s) z =
      z - ((dotProduct s z) / (dotProduct s s)) • s := by
  have haction := congrArg
    (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦ T z)
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin
      ((1 : Matrix (Fin d) (Fin d) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s))
  refine haction.trans ?_
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.vecMulVec_mulVec, sub_eq_add_neg]
  ring

/-- The orthogonal projector complement does not increase Euclidean vector norms. -/
private lemma rankOneProjectorComplement_apply_norm_le
    (s z : EuclideanSpace ℝ (Fin d)) :
    ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
        ((1 : Matrix (Fin d) (Fin d) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s) z‖ ≤
      ‖z‖ := by
  by_cases hs : s = 0
  · subst hs
    simp
  · set c : ℝ := (dotProduct s z) / (dotProduct s s)
    have hss : dotProduct s s ≠ 0 := by
      intro hzero
      exact hs <| by
        simpa using congrArg (WithLp.toLp 2) ((dotProduct_self_eq_zero).1 hzero)
    rw [rankOneProjectorComplement_apply]
    have hc : c * dotProduct s s = dotProduct s z := by
      dsimp [c]
      field_simp [hss]
    have horthDot : dotProduct (z - c • s) (c • s) = 0 := by
      calc
        dotProduct (z - c • s) (c • s)
            = c * (dotProduct z s - c * dotProduct s s) := by
                simp [dotProduct_smul]
        _ = c * (dotProduct z s - dotProduct s z) := by rw [hc]
        _ = 0 := by simp [dotProduct_comm]
    have hsq : ‖z‖ ^ 2 = ‖z - c • s‖ ^ 2 + ‖c • s‖ ^ 2 := by
      calc
        ‖z‖ ^ 2 = ‖(z - c • s) + c • s‖ ^ 2 := by
          congr 1
          abel
        _ = ‖z - c • s‖ ^ 2 + 2 * inner ℝ (z - c • s) (c • s) + ‖c • s‖ ^ 2 := by
          rw [norm_add_sq_real]
        _ = ‖z - c • s‖ ^ 2 + 2 * dotProduct (z - c • s) (c • s) + ‖c • s‖ ^ 2 := by
          simp [PiLp.inner_apply, dotProduct, mul_comm]
        _ = ‖z - c • s‖ ^ 2 + ‖c • s‖ ^ 2 := by
          rw [horthDot]
          ring
    have hnonneg : 0 ≤ ‖c • s‖ ^ 2 := by positivity
    have hsquare_le : ‖z - c • s‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsquare_le

/-- The normalized rank-one projector complement has Euclidean operator norm at most one.
At the zero vector the matrix is the identity. -/
theorem l2_opNorm_rankOneProjectorComplement_le_one
    (s : EuclideanSpace ℝ (Fin d)) :
    ‖((1 : Matrix (Fin d) (Fin d) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)‖ ≤ 1 := by
  -- Bound the operator norm through the pointwise orthogonal-projection estimate.
  have hbound :
      ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
          ((1 : Matrix (Fin d) (Fin d) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
    intro z
    calc
      ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
          ((1 : Matrix (Fin d) (Fin d) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s) z‖
          ≤ ‖z‖ := rankOneProjectorComplement_apply_norm_le s z
      _ = 1 * ‖z‖ := by ring
  exact
    (Matrix.l2_opNorm_toEuclideanCLM
      ((1 : Matrix (Fin d) (Fin d) ℝ) - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)).symm.trans_le hbound

end

end Matrix

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The Euclidean linear map associated to `Aᴴ * A` is `A† ∘ A`. -/
theorem conjTranspose_mul_self_toEuclideanLin [DecidableEq m] (A : Matrix m n 𝕜) :
    (Aᴴ * A).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using Matrix.toLin_mul
    (v₁ := (EuclideanSpace.basisFun n 𝕜).toBasis)
    (v₂ := (EuclideanSpace.basisFun m 𝕜).toBasis)
    (v₃ := (EuclideanSpace.basisFun n 𝕜).toBasis) Aᴴ A

/-- The Euclidean linear map associated to `A * Aᴴ` is `A ∘ A†`. -/
theorem mul_conjTranspose_toEuclideanLin [DecidableEq m] (A : Matrix m n 𝕜) :
    (A * Aᴴ).toEuclideanLin = A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using Matrix.toLin_mul
    (v₁ := (EuclideanSpace.basisFun m 𝕜).toBasis)
    (v₂ := (EuclideanSpace.basisFun n 𝕜).toBasis)
    (v₃ := (EuclideanSpace.basisFun m 𝕜).toBasis) A Aᴴ

/-- The Euclidean linear map of `vecMulVec u (star v)` is the rank-one operator `u ⊗ v*`. -/
theorem vecMulVec_star_toEuclideanLin_eq_rankOne
    (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    (Matrix.vecMulVec u (star v)).toEuclideanLin =
      (InnerProductSpace.rankOne 𝕜 u v).toLinearMap := by
  have h :=
    congrArg Matrix.toEuclideanLin
      (InnerProductSpace.symm_toEuclideanLin_rankOne (𝕜 := 𝕜) u v)
  simpa using h.symm

end Matrix
