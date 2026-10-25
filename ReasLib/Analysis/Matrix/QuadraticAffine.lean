/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.LinearAlgebra.Matrix.QuadraticAffine
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Quadratic-affine functions

A quadratic-affine function on a finite real product, together with its
evaluation and its affine-minus-quadratic normalization.
-/

open Matrix

universe u

noncomputable section

/-- Along a kernel ray of a real matrix, the affine-minus-quadratic objective
is an affine function of the scalar parameter. -/
public lemma quadraticAffineObjective_on_kernel_ray
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y v : (EuclideanSpace ℝ (Fin n))) (c α : ℝ) (hv : A *ᵥ v = 0) :
    dotProduct y (α • v) - quadratic_affine_function A b c (α • v) =
      α * dotProduct (y - b) v - c := by
  have hsub : b.ofLp - y.ofLp = -((y - b).ofLp) := by
    ext i
    simp
  -- Rewrite the objective once, then use the kernel hypothesis to kill the quadratic term.
  rw [quadraticAffineObjective_rewrite, Matrix.mulVec_smul, hv, smul_zero, dotProduct_zero,
    mul_zero, dotProduct_smul, hsub, neg_dotProduct]
  rw [show α • -((y - b).ofLp ⬝ᵥ v.ofLp) = α * -((y - b).ofLp ⬝ᵥ v.ofLp) by rfl]
  ring

end
