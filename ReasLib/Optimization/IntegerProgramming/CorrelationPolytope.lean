/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Vec
public import ReasLib.Analysis.Matrix.Symmetric
public import ReasLib.LinearAlgebra.Matrix.Trace
public import ReasLib.Optimization.IntegerProgramming.ZeroOne
import Mathlib.Tactic.Ring

/-!
# The correlation polytope

The correlation polytope is the convex hull of the matrices `bbᵀ` for
binary vectors `b` in the space of real symmetric matrices. For each real
vector `a`, the trace pairing with `2 Diag(a) - aaᵀ` is at most one
throughout the polytope. At a binary generator the inequality has slack
`(1 - a · b)²`.
-/

open scoped Matrix

public section

noncomputable section

namespace ReasLib.Optimization.IntegerProgramming.CorrelationPolytope

/-- The symmetric correlation-coordinate space on `Fin n` is the real matrix submodule
self-adjoint for the identity form. -/
abbrev Space (n : ℕ) :=
  ↥(selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Correlation-space points act as their underlying symmetric matrices. -/
scoped instance instCoeFunSpace {n : ℕ} :
    CoeFun (Space n) fun _ ↦ Fin n → Fin n → ℝ :=
  ⟨fun x ↦ x.1⟩

/-- The ambient symmetric matrix underlying a correlation-space point. -/
@[expose] def Space.toMatrix {n : ℕ} (x : Space n) : Matrix (Fin n) (Fin n) ℝ :=
  x.1

/-- The ambient matrix attached to a subset of `Fin n` has entries given by the products of
the corresponding indicator coordinates. -/
@[expose] def vertexMatrix {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0)

/-- The ambient matrix attached to a correlation vertex is symmetric. -/
theorem vertexMatrix_isSymm {n : ℕ} (S : Finset (Fin n)) :
    (vertexMatrix S).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp [vertexMatrix, mul_comm]

/-- The ambient matrix attached to a correlation vertex belongs to the submodule
self-adjoint for the identity form. -/
theorem vertexMatrix_mem {n : ℕ} (S : Finset (Fin n)) :
    vertexMatrix S ∈
      selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  RealSymmetricMatrixSpace.mem_iff_isSymm.mpr (vertexMatrix_isSymm S)

/-- The correlation vertex attached to a finite subset is its indicator self-outer product
in the symmetric space, with the zero matrix for the empty subset. -/
@[expose] def vertex {n : ℕ} (S : Finset (Fin n)) : Space n :=
  ⟨vertexMatrix S, vertexMatrix_mem S⟩

/-- The ambient matrix of the correlation vertex attached to a finite subset is its
indicator-coordinate matrix. -/
@[simp] theorem vertex_toMatrix {n : ℕ} (S : Finset (Fin n)) :
    (vertex S).toMatrix = vertexMatrix S :=
  rfl

/-- Every correlation-space point has a symmetric underlying real matrix. -/
theorem Space.isSymm {n : ℕ} (x : Space n) : x.1.IsSymm :=
  RealSymmetricMatrixSpace.mem_iff_isSymm.mp x.property

/-- The ambient matrix projection preserves addition of correlation-space points. -/
@[simp] theorem Space.toMatrix_add {n : ℕ} (x y : Space n) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix :=
  rfl

/-- The ambient matrix projection preserves real scalar multiplication. -/
@[simp] theorem Space.toMatrix_smul {n : ℕ} (a : ℝ) (x : Space n) :
    (a • x).toMatrix = a • x.toMatrix :=
  rfl

/-- An entry of the ambient vertex matrix is the product of two subset indicators. -/
@[simp] theorem vertexMatrix_apply {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    vertexMatrix S i j =
      (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0) :=
  rfl

/-- The diagonal entries of a correlation vertex are its membership
indicators. -/
theorem vertex_apply_diag {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    vertex S i i = if i ∈ S then (1 : ℝ) else 0 := by
  -- On the diagonal, the rank-one matrix is the square of a `0/1` indicator, hence unchanged.
  by_cases hi : i ∈ S
  · simp [vertex, vertexMatrix, hi]
  · simp [vertex, vertexMatrix, hi]

/-- The entries of a correlation vertex are products of the
two endpoint indicators. -/
theorem vertex_apply {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    vertex S i j =
      (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0) := by
  -- This is the definition of the ambient rank-one correlation vertex matrix.
  rfl

/-- The correlation vertices on `Fin n` range over the indicator self-outer products of all
finite subsets. -/
@[expose] def vertices (n : ℕ) : Set (Space n) :=
  Set.range fun S : Finset (Fin n) ↦ vertex S

/-- The real correlation polytope on `Fin n` is the convex hull of the correlation vertices
attached to its finite subsets. -/
@[expose] def polytope (n : ℕ) : Set (Space n) :=
  convexHull ℝ (vertices n)

/-- The correlation polytope equals the convex hull of its subset-indexed indicator
self-outer products. -/
theorem polytope_eq_convexHull (n : ℕ) :
    polytope n = convexHull ℝ (vertices n) :=
  rfl

/-- The correlation cut coefficient matrix of a real vector `a` is `2 Diag(a) - aaᵀ`. -/
@[expose] def cutMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 : ℝ) • Matrix.diagonal a - Matrix.vecMulVec a a

/-- The trace pairing of `Diag(a)` with `bbᵀ` equals the dot product of `a` and `b`
when `b` is binary. -/
theorem trace_diagonal_mul_vecMulVec_eq_dotProduct
    {n : ℕ} (a b : Fin n → ℝ) (hb : is_zero_one_vector b) :
    Matrix.trace (Matrix.diagonal a * Matrix.vecMulVec b b) = a ⬝ᵥ b := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.mulVec_diagonal, mul_assoc]
  calc
    a i * (b i * b i) = a i * b i ^ 2 := by rw [pow_two]
    _ = a i * b i := by rw [is_zero_one_vector.sq_eq_self hb i]

/-- The dot product of the vectorized cut matrix and a real matrix `Y` equals the trace of
the cut matrix multiplied by `Y`. -/
theorem cutMatrix_vec_dot_eq_trace
    {n : ℕ} (a : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    (cutMatrix a).vec ⬝ᵥ Y.vec = Matrix.trace (cutMatrix a * Y) := by
  rw [Matrix.vec_dotProduct_vec]
  simp only [cutMatrix, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]

/-- The trace sublevel set at `1` for the cut coefficient matrix of a real vector `a`
is convex in the symmetric correlation-coordinate space. -/
theorem convex_cutSublevel {n : ℕ} (a : Fin n → ℝ) :
    Convex ℝ
      {Y : Space n | Matrix.trace (cutMatrix a * Y.toMatrix) ≤ 1} := by
  let traceLinear : Space n →ₗ[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin n) ℝ ℝ).comp
      ((mulLeftLinearMap (Fin n) ℝ (cutMatrix a)).comp
        (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).subtype)
  exact (convex_Iic (1 : ℝ)).linear_preimage traceLinear

/-- The ambient correlation vertex matrix is the self-outer product of its subset indicator. -/
theorem vertexMatrix_eq_vecMulVec_indicator {n : ℕ} (S : Finset (Fin n)) :
    vertexMatrix S =
      Matrix.vecMulVec
        (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0)
        (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0) :=
  rfl

/-- The cut slack at `bbᵀ` is the square of one minus the dot product of `a` and `b`,
for arbitrary real `a` and binary `b`. -/
theorem cut_slack_at_vertex {n : ℕ} (a b : Fin n → ℝ) (hb : is_zero_one_vector b) :
    1 - Matrix.trace (cutMatrix a * Matrix.vecMulVec b b) = (1 - a ⬝ᵥ b) ^ 2 := by
  simp only [cutMatrix]
  rw [sub_mul, Matrix.trace_sub, smul_mul_assoc, Matrix.trace_smul,
    trace_diagonal_mul_vecMulVec_eq_dotProduct a b hb,
    Matrix.trace_vecMulVec_mul_vecMulVec_eq_dotProduct_sq]
  ring

/-- The correlation vertex attached to any finite subset satisfies the cut inequality
for every real coefficient vector. -/
theorem vertex_mem_cutSublevel {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    vertex S ∈ {Y : Space n | Matrix.trace (cutMatrix a * Y.toMatrix) ≤ 1} := by
  let b : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have hb : is_zero_one_vector b := is_zero_one_vector_finsetIndicator S
  change Matrix.trace (cutMatrix a * (vertex S).toMatrix) ≤ 1
  rw [vertex_toMatrix, vertexMatrix_eq_vecMulVec_indicator]
  have hslack : 0 ≤ 1 - Matrix.trace (cutMatrix a * Matrix.vecMulVec b b) := by
    rw [cut_slack_at_vertex a b hb]
    exact sq_nonneg (1 - a ⬝ᵥ b)
  exact sub_nonneg.mp hslack

/-- For every real vector `a`, the trace pairing with `2 Diag(a) - aaᵀ` is at most `1`
throughout the correlation polytope. -/
theorem cut_valid {n : ℕ} (a : Fin n → ℝ) {Y : Space n} (hY : Y ∈ polytope n) :
    Matrix.trace (cutMatrix a * Y.toMatrix) ≤ 1 := by
  have hvertices :
      vertices n ⊆ {Z : Space n | Matrix.trace (cutMatrix a * Z.toMatrix) ≤ 1} := by
    rintro _ ⟨S, rfl⟩
    exact vertex_mem_cutSublevel a S
  rw [polytope_eq_convexHull] at hY
  exact (convexHull_min hvertices (convex_cutSublevel a)) hY

end ReasLib.Optimization.IntegerProgramming.CorrelationPolytope
