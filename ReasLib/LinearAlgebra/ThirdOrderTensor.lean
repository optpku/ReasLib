/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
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

/-- The full Frobenius norm `‖T‖_F` of a third-order tensor is the norm of its fully flattened
coordinate vector. -/
@[expose] public def fullFrobeniusNorm (T : ThirdOrderTensor n) : ℝ :=
  ‖flatten T‖

/-- Unfolding `T.fullFrobeniusNorm` gives the norm of the fully flattened coordinate vector. -/
public theorem fullFrobeniusNorm_eq_flatten_norm (T : ThirdOrderTensor n) :
    T.fullFrobeniusNorm = ‖flatten T‖ := rfl


end ThirdOrderTensor
