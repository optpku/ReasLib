/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Third-order tensors over the reals

A third-order tensor is represented by a real coordinate array indexed by three copies of
`Fin n`. Fixing the first index gives a horizontal matrix face. The module defines rank-one
outer products and contraction in the last two indices. Contracting a rank-one tensor scales
its first vector by the product of two dot products.

The module also defines the ℓ² norm of the horizontal face sup norms and the full Frobenius
norm obtained by putting all coordinates in a nested Euclidean space. In that space, the
inner product against a rank-one tensor is the dot product of its first vector with the
corresponding contraction.
-/

noncomputable section

open scoped BigOperators

variable {n : ℕ}

/-- A third-order tensor on `ℝ^n` is represented by its coordinate
entries `T i j k : ℝ`, equivalently by its `n` horizontal faces indexed by `i : Fin n`. -/
public abbrev ThirdOrderTensor (n : ℕ) := Fin n → Fin n → Fin n → ℝ

namespace ThirdOrderTensor

/-- The `i`-th horizontal face of a third-order tensor is the matrix with entries
`T i j k`. -/
@[expose] public def horizontalFace (T : ThirdOrderTensor n) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j k ↦ T i j k

/-- The entries of the `i`-th horizontal face are the corresponding tensor coordinates. -/
public theorem horizontalFace_apply
    (T : ThirdOrderTensor n) (i j k : Fin n) :
    T.horizontalFace i j k = T i j k := rfl

/-- The rank-one tensor formed from three Euclidean vectors is their coordinate outer product,
with entries `u i * v j * w k`. -/
@[expose] public def rankOne (u v w : EuclideanSpace ℝ (Fin n)) : ThirdOrderTensor n :=
  fun i j k ↦ u i * v j * w k

public section

scoped[ThirdOrderTensor] notation:max "⟪" u ", " v ", " w "⟫₃" => rankOne u v w

end

open scoped ThirdOrderTensor

/-- Each entry of the coordinate outer product is the product of the three corresponding vector
coordinates. -/
@[simp] public theorem rankOne_apply (u v w : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    (⟪u, v, w⟫₃) i j k = u i * v j * w k := rfl

/-- Entry `(j, k)` of the `i`-th horizontal face of the coordinate outer product is
`u i * v j * w k`. -/
@[simp] public theorem horizontalFace_rankOne_apply
    (u v w : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    ((⟪u, v, w⟫₃).horizontalFace i) j k = u i * v j * w k := rfl

/-- The `i`-th horizontal face of the coordinate outer product of `u`, `v`, and `w`
is the matrix outer product of `v` and `w` scaled by `u i`. -/
public theorem horizontalFace_rankOne (u v w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (⟪u, v, w⟫₃).horizontalFace i = u i • Matrix.vecMulVec v w := by
  ext j k
  simp [Matrix.vecMulVec_apply, mul_assoc]

/-- The tensor-vector-vector contraction `T v w` is the vector whose `i`-th component is
`vᵀ (T.horizontalFace i) w`. -/
@[expose] public def mulVecVec (T : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ dotProduct v ((T.horizontalFace i).mulVec w)

/-- Evaluating `T.mulVecVec v w` at `i` gives the corresponding face contraction
`vᵀ (T.horizontalFace i) w`. -/
public theorem mulVecVec_apply
    (T : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    T.mulVecVec v w i = dotProduct v ((T.horizontalFace i).mulVec w) := rfl

/-- Expanding the `i`-th component of `T.mulVecVec v w` gives the coordinate formula
`∑ j, ∑ k, T i j k * v j * w k`. -/
public theorem mulVecVec_apply_eq_sum
    (T : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    T.mulVecVec v w i = ∑ j : Fin n, ∑ k : Fin n, T i j k * v j * w k := by
  rw [ThirdOrderTensor.mulVecVec_apply, Matrix.dot_mulVec_eq_sum_sum]
  simp_rw [ThirdOrderTensor.horizontalFace_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  ac_rfl

/-- Contraction by `mulVecVec` is additive in the tensor argument. -/
public theorem add_mulVecVec
    (T U : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) :
    (T + U).mulVecVec v w = T.mulVecVec v w + U.mulVecVec v w := by
  -- The tensor contraction is coordinatewise linear in the tensor entries.
  ext i
  simp [ThirdOrderTensor.mulVecVec_apply_eq_sum, add_mul, Finset.sum_add_distrib]

/-- Contraction by `mulVecVec` commutes with scalar multiplication of the tensor. -/
public theorem smul_mulVecVec
    (c : ℝ) (T : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) :
    (c • T).mulVecVec v w = c • T.mulVecVec v w := by
  -- The tensor contraction is coordinatewise linear, so the scalar factor pulls through each
  -- coordinate sum.
  ext i
  simp [ThirdOrderTensor.mulVecVec_apply_eq_sum, mul_assoc, Finset.mul_sum]

/-- Contraction by `mulVecVec` distributes over finite tensor sums. -/
public theorem sum_mulVecVec
    {ι : Type*} (K : Finset ι) (F : ι → ThirdOrderTensor n)
    (v w : EuclideanSpace ℝ (Fin n)) :
    (Finset.sum K F).mulVecVec v w = Finset.sum K (fun k ↦ (F k).mulVecVec v w) := by
  -- Induct on the finite sum and use additivity at each insertion step.
  classical
  induction K using Finset.induction with
  | empty =>
      ext i
      simp [ThirdOrderTensor.mulVecVec_apply_eq_sum]
  | @insert a K ha hK =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVecVec, hK]

/-- Contraction by `mulVecVec` is compatible with tensor negation. -/
public theorem neg_mulVecVec
    (T : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) :
    (-T).mulVecVec v w = -T.mulVecVec v w := by
  -- The tensor contraction is coordinatewise linear, so negation passes through each sum.
  ext i
  simp [ThirdOrderTensor.mulVecVec_apply_eq_sum]

/-- Contraction by `mulVecVec` preserves tensor subtraction. -/
public theorem sub_mulVecVec
    (T U : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) :
    (T - U).mulVecVec v w = T.mulVecVec v w - U.mulVecVec v w := by
  -- Rewrite subtraction as addition plus negation and reuse the linearity lemmas.
  simpa [sub_eq_add_neg, neg_mulVecVec] using
    add_mulVecVec T (-U) v w

/-- The rank-one tensor `u ⊗ v ⊗ w` contracts to two dot-product
weights times `u`. -/
public theorem rankOne_mulVecVec
    (u v w x y : EuclideanSpace ℝ (Fin n)) :
    (⟪u, v, w⟫₃ : ThirdOrderTensor n).mulVecVec x y =
      (dotProduct x v * dotProduct y w) • u := by
  -- The matrix rank-one face formula reduces the contraction to two Euclidean dot products.
  ext i
  rw [ThirdOrderTensor.mulVecVec_apply, ThirdOrderTensor.horizontalFace_rankOne]
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp [dotProduct_smul, dotProduct_comm, mul_assoc, mul_comm]

/-- The norm is the `ℓ²` norm of the sup norms of the horizontal faces. -/
@[expose] public def frobeniusNorm (T : ThirdOrderTensor n) : ℝ :=
  ‖WithLp.toLp 2 T‖

/-- The outer `WithLp` wrapper gives the `ℓ²` norm across slices, each with its finite Pi
sup norm. -/
public theorem frobeniusNorm_eq (T : ThirdOrderTensor n) :
    T.frobeniusNorm = ‖WithLp.toLp 2 T‖ := rfl

/-- The nested `PiLp` Hilbert space of the full coordinate array of a third-order tensor,
with an ℓ² norm at each of the three index levels. -/
public abbrev Flattened (n : ℕ) :=
  PiLp 2 fun _ : Fin n ↦ PiLp 2 fun _ : Fin n ↦ PiLp 2 fun _ : Fin n ↦ ℝ

/-- Flatten a third-order tensor into the nested `PiLp` Hilbert space by placing each
entry `T i j k` at its corresponding index, retaining all `n^3` coordinates. -/
@[expose] public def flatten (T : ThirdOrderTensor n) : Flattened n :=
  WithLp.toLp 2 fun i : Fin n ↦
    WithLp.toLp 2 fun j : Fin n ↦
      WithLp.toLp 2 fun k : Fin n ↦ T i j k

/-- Flattening a third-order tensor only repackages its
coordinates into the nested PiLp space. -/
@[simp] public theorem flatten_apply
    (T : ThirdOrderTensor n) (i j k : Fin n) :
    (((ThirdOrderTensor.flatten T).ofLp i).ofLp j).ofLp k = T i j k := by
  -- Unfolding the nested `WithLp.toLp` wrappers recovers the original tensor coordinate.
  simp [ThirdOrderTensor.flatten]

/-- A tensor whose flattening is zero has every coordinate equal to zero. -/
public theorem eq_zero_of_flatten_eq_zero
    {T : ThirdOrderTensor n} (hT : ThirdOrderTensor.flatten T = 0) :
    T = 0 := by
  -- Evaluate the flattened equality on each nested coordinate to recover the original entries.
  ext i j k
  have hcoord :=
    congrArg (fun U : ThirdOrderTensor.Flattened n ↦ ((U.ofLp i).ofLp j).ofLp k) hT
  simpa [ThirdOrderTensor.flatten_apply] using hcoord

/-- Flattening preserves tensor subtraction because it acts coordinatewise. -/
public theorem flatten_sub
    (T U : ThirdOrderTensor n) :
    ThirdOrderTensor.flatten (T - U) = ThirdOrderTensor.flatten T - ThirdOrderTensor.flatten U := by
  -- Extensionality on the nested `PiLp` coordinates reduces the subtraction identity to the
  -- coordinate arrays.
  ext i j k
  simp [ThirdOrderTensor.flatten]

/-- The flattened inner product with a rank-one tensor agrees
with the contraction `T.mulVecVec v w` paired against `u`. -/
public theorem flatten_rankOne_inner
    (u v w : EuclideanSpace ℝ (Fin n)) (T : ThirdOrderTensor n) :
    inner ℝ (ThirdOrderTensor.flatten (⟪u, v, w⟫₃ : ThirdOrderTensor n))
      (ThirdOrderTensor.flatten T) =
      dotProduct u (T.mulVecVec v w) := by
  -- Expand the nested `PiLp` inner product and identify the resulting coordinate sum with the
  -- defining contraction formula.
  rw [ThirdOrderTensor.flatten, ThirdOrderTensor.flatten, dotProduct, PiLp.inner_apply]
  simp_rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [ThirdOrderTensor.rankOne_apply]
  calc
    ∑ x, ∑ y, ∑ z, T x y z * (u.ofLp x * v.ofLp y * w.ofLp z) =
        ∑ x, u.ofLp x * (∑ y, ∑ z, T x y z * (v.ofLp y * w.ofLp z)) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      calc
        ∑ y, ∑ z, T x y z * (u.ofLp x * v.ofLp y * w.ofLp z) =
            ∑ y, ∑ z, u.ofLp x * (T x y z * (v.ofLp y * w.ofLp z)) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          refine Finset.sum_congr rfl ?_
          intro z hz
          ring
        _ = u.ofLp x * (∑ y, ∑ z, T x y z * (v.ofLp y * w.ofLp z)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro y hy
          rw [Finset.mul_sum]
    _ = dotProduct u (T.mulVecVec v w) := by
      simp [dotProduct, ThirdOrderTensor.mulVecVec_apply_eq_sum, mul_assoc]

/-- The full Frobenius norm `‖T‖_F` of a third-order tensor is the norm of its fully flattened
coordinate vector. -/
@[expose] public def fullFrobeniusNorm (T : ThirdOrderTensor n) : ℝ :=
  ‖flatten T‖

/-- Unfolding `T.fullFrobeniusNorm` gives the norm of the fully flattened coordinate vector. -/
public theorem fullFrobeniusNorm_eq_flatten_norm (T : ThirdOrderTensor n) :
    T.fullFrobeniusNorm = ‖flatten T‖ := rfl


end ThirdOrderTensor
