/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Product rules for gradients

The Riesz map is conjugate linear, so the coefficients in the product rule are conjugated.
The existing real `gradient_mul` interface is retained in `ReasLib.Analysis.Calculus.Gradient`.
-/

public section
noncomputable section

open InnerProductSpace
open scoped Gradient

variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {f g : E → 𝕜} {f' g' x : E} {s : Set E}

/-- The product rule for gradients within a set, with conjugated coefficients. -/
theorem HasGradientWithinAt.mul (hf : HasGradientWithinAt f f' s x)
    (hg : HasGradientWithinAt g g' s x) :
    HasGradientWithinAt (fun y ↦ f y * g y)
      ((starRingEnd 𝕜) (f x) • g' + (starRingEnd 𝕜) (g x) • f') s x := by
  rw [hasGradientWithinAt_iff_hasFDerivWithinAt]
  simpa only [map_add, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply]
    using! hf.hasFDerivWithinAt.mul hg.hasFDerivWithinAt

/-- The product rule for gradients at a point, with conjugated coefficients. -/
theorem HasGradientAt.mul (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y)
      ((starRingEnd 𝕜) (f x) • g' + (starRingEnd 𝕜) (g x) • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [map_add, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply]
    using! hf.hasFDerivAt.mul hg.hasFDerivAt

/-- The gradient of a product over either scalar field. -/
theorem gradient_fun_mul (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (fun y ↦ f y * g y) x =
      (starRingEnd 𝕜) (f x) • ∇ g x + (starRingEnd 𝕜) (g x) • ∇ f x :=
  (hf.hasGradientAt.mul hg.hasGradientAt).gradient
