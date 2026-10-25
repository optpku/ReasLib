/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

universe u

open Matrix

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The sum of the coordinate scalar functionals on a finite real coordinate space
is the algebraic dual functional given by the dot product. -/
theorem lsum_toSpanSingleton_eq_dotProductEquiv (y : ι → ℝ) :
    LinearMap.lsum ℝ (fun _ : ι ↦ ℝ) ℝ
        (fun i ↦ LinearMap.toSpanSingleton ℝ ℝ (y i)) =
      dotProductEquiv ℝ ι y := by
  ext x
  simp [LinearMap.lsum_apply, dotProductEquiv, dotProduct, mul_comm]
