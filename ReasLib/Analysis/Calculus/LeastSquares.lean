/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The gradient of a scaled squared affine residual. The scalar may have either sign;
no injectivity or nonzero condition on the operator is needed. -/
theorem ContinuousLinearMap.hasGradientAt_const_mul_norm_sub_sq (A : E →L[ℝ] F) (c : ℝ) (b : F) (x : E) :
    HasGradientAt (fun u : E => c * ‖A u-b‖ ^ 2) ((2*c) • A.adjoint (A x-b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hA : HasFDerivAt (fun u : E => A u-b) A x := A.hasFDerivAt.sub_const b
  convert! hA.norm_sq.const_mul c using 1
  ext u
  simp [InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, mul_comm, mul_assoc]
