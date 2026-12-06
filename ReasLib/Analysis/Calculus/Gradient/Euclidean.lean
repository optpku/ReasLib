/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gradients in the standard Euclidean basis

The coordinates of the gradient of a real-valued function are the values of its Fréchet
derivative on the standard unit vectors. The Riesz dual of a vector supported at one
coordinate is the corresponding coordinate projection scaled by that entry. In particular,
the gradient of a coordinate projection is the associated unit vector.
-/

public section

noncomputable section

open scoped Gradient
open EuclideanSpace

universe u

variable {ι : Type u} [Fintype ι]

/-- At a differentiability point, the gradient coordinates of a real-valued function on a
finite-dimensional Euclidean space are its Fréchet derivatives in the standard basis directions. -/
theorem gradient_eq_pi_fderiv_stdBasis
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (_hf : DifferentiableAt ℝ f x) :
    ∇ f x = fun i ↦ fderiv ℝ f x (basisFun ι ℝ i) := by
  ext i
  rw [← inner_basisFun_real]
  exact inner_gradient_left

/-- The coordinate of the gradient of a real-valued function on a finite-dimensional Euclidean
space equals its Fréchet derivative applied to the corresponding standard unit vector. This
specialization of the gradient-pairing identity holds at every point. -/
theorem gradient_apply_eq_fderiv_single [DecidableEq ι]
    (J : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι) (i : ι) :
    gradient J f i = fderiv ℝ J f (EuclideanSpace.single i (1 : ℝ)) := by
  calc
    gradient J f i = inner ℝ (gradient J f) (EuclideanSpace.single i (1 : ℝ)) := by
      simpa using (EuclideanSpace.inner_single_right i (1 : ℝ) (gradient J f)).symm
    _ = fderiv ℝ J f (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left

namespace EuclideanSpace

/-- The Riesz dual of the vector supported at coordinate `i` with value `a` is `a` times
the coordinate projection. -/
theorem toDual_single_eq_smul_proj [DecidableEq ι] (i : ι) (a : ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (single i a) =
      a • PiLp.proj 2 (fun _ : ι ↦ ℝ) i := by
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- The gradient of the `i`-th coordinate projection is the standard unit vector at `i`
at every point of a finite real Euclidean space. -/
theorem hasGradientAt_coordinate [DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ y i) (single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_single_eq_smul_proj, one_smul]
  exact PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : ι ↦ ℝ) x i

end EuclideanSpace
