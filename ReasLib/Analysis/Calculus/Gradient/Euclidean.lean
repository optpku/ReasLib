/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.Normed.Group.Square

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

/-- Riesz duality identifies the gradient norm with the operator norm of the
derivative, including at points where both have the default value zero. -/
theorem norm_gradient_eq_norm_fderiv {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (u : H → 𝕜) (x : H) :
    ‖gradient u x‖ = ‖fderiv 𝕜 u x‖ :=
  (InnerProductSpace.toDual 𝕜 H).symm.norm_map _

theorem tsupport_gradient_subset {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {u : H → 𝕜} :
    tsupport (gradient u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  refine Function.support_subset_iff'.mpr fun x hx => ?_
  rw [← norm_eq_zero, norm_gradient_eq_norm_fderiv, fderiv_of_notMem_tsupport 𝕜 hx, norm_zero]

/-- Recover the entire gradient from the coordinate derivatives. -/
theorem gradient_eq_toLp_fderiv_single [DecidableEq ι] (u : EuclideanSpace ℝ ι → ℝ) :
    gradient u = fun x => WithLp.toLp 2 fun i => fderiv ℝ u x (single i 1) := by
  ext x i
  exact gradient_apply_eq_fderiv_single u x i

/-- Bound a vector given by the coordinate product rule. No differentiability
assumption is needed once the coordinate identities are known. -/
theorem norm_sq_le_of_apply_eq_mul_add_fderiv [DecidableEq ι]
    {G v x : EuclideanSpace ℝ ι} {a b c : ℝ} {η : EuclideanSpace ℝ ι → ℝ}
    (h : ∀ i, G i = a * b * v i + fderiv ℝ η x (single i 1) * c) :
    ‖G‖ ^ 2 ≤ 2 * (a ^ 2 * b ^ 2 * ‖v‖ ^ 2) + 2 * (‖fderiv ℝ η x‖ ^ 2 * c ^ 2) := by
  have he : G = (a * b) • v + c • gradient η x := by
    ext i
    rw [h, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      gradient_apply_eq_fderiv_single, smul_eq_mul, smul_eq_mul, mul_comm c]
  rw [he, ← mul_pow, mul_comm (‖fderiv ℝ η x‖ ^ 2), ← norm_gradient_eq_norm_fderiv]
  exact norm_smul_add_smul_sq_le _ _ _ _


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
