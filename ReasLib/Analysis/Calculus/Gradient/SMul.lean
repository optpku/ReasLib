/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Constant scalar rules for gradients

The Riesz map is conjugate linear: multiplying a scalar-valued function by `c`
multiplies its gradient by the conjugate of `c`. Real specializations use the same API.
-/

public section
noncomputable section

open InnerProductSpace
open scoped Gradient

variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {f : E → 𝕜} {f' x : E} {L : Filter E} {s : Set E}

/-- Constant scalar multiplication transports a gradient along any filter,
with conjugation of the scalar. -/
theorem HasGradientAtFilter.const_smul (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun y ↦ c • f y) ((starRingEnd 𝕜) c • f') x L := by
  have hmap : c • (toDual 𝕜 E) f' = (toDual 𝕜 E) ((starRingEnd 𝕜) c • f') := by
    rw [map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply]
  unfold HasGradientAtFilter at hf ⊢
  rw [← hmap]
  exact hf.const_smul c

/-- Constant scalar multiplication transports a gradient within a set. -/
theorem HasGradientWithinAt.const_smul (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ c • f y) ((starRingEnd 𝕜) c • f') s x :=
  HasGradientAtFilter.const_smul hf c

/-- Constant scalar multiplication transports a gradient at a point. -/
theorem HasGradientAt.const_smul (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun y ↦ c • f y) ((starRingEnd 𝕜) c • f') x :=
  HasGradientAtFilter.const_smul hf c

/-- The gradient of a constant scalar multiple at a differentiability point. -/
theorem gradient_const_smul (hf : DifferentiableAt 𝕜 f x) (c : 𝕜) :
    ∇ (fun y ↦ c • f y) x = (starRingEnd 𝕜) c • ∇ f x :=
  (hf.hasGradientAt.const_smul c).gradient

/-- Right multiplication by a scalar transports a gradient within a set. -/
theorem HasGradientWithinAt.mul_const (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ f y * c) ((starRingEnd 𝕜) c • f') s x := by
  simpa only [smul_eq_mul, mul_comm c] using hf.const_smul c

/-- Right multiplication by a scalar transports a gradient at a point. -/
theorem HasGradientAt.mul_const (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun y ↦ f y * c) ((starRingEnd 𝕜) c • f') x := by
  simpa only [smul_eq_mul, mul_comm c] using hf.const_smul c

/-- The gradient of a right constant multiple at a differentiability point. -/
theorem gradient_mul_const (hf : DifferentiableAt 𝕜 f x) (c : 𝕜) :
    ∇ (fun y ↦ f y * c) x = (starRingEnd 𝕜) c • ∇ f x :=
  (hf.hasGradientAt.mul_const c).gradient

/-- Left multiplication by a scalar transports a gradient within a set. -/
theorem HasGradientWithinAt.const_mul (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ c * f y) ((starRingEnd 𝕜) c • f') s x := by
  simpa only [smul_eq_mul] using hf.const_smul c

/-- Left multiplication by a scalar transports a gradient at a point. -/
theorem HasGradientAt.const_mul (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun y ↦ c * f y) ((starRingEnd 𝕜) c • f') x := by
  simpa only [smul_eq_mul] using hf.const_smul c

/-- The gradient of a left constant multiple at a differentiability point. -/
theorem gradient_const_mul (hf : DifferentiableAt 𝕜 f x) (c : 𝕜) :
    ∇ (fun y ↦ c * f y) x = (starRingEnd 𝕜) c • ∇ f x :=
  (hf.hasGradientAt.const_mul c).gradient
