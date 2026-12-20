/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.CriticalPoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Critical points and vanishing gradients

A critical point of a real-valued function on a complete real inner-product
space is a point of differentiability at which the gradient vanishes. The
module also gives the first-order necessary condition for a differentiable
local minimizer in an open set, in both Fréchet derivative and gradient form.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace ReasLib

section

variable [CompleteSpace E]

/-- At a critical point of a real-valued function on a complete real inner-product space,
the zero vector is a gradient witness. -/
theorem IsCriticalPoint.hasGradientAt {f : E → ℝ} {x : E}
    (h : IsCriticalPoint ℝ f x) : HasGradientAt f 0 x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  simpa only [map_zero] using h.hasFDerivAt

/-- A real-valued function on a complete real inner-product space has zero gradient
at each of its critical points. -/
theorem IsCriticalPoint.gradient_eq_zero {f : E → ℝ} {x : E}
    (h : IsCriticalPoint ℝ f x) : gradient f x = 0 :=
  h.hasGradientAt.gradient

/-- On a complete real inner-product space, a point is critical for a real-valued function
exactly when the gradient vanishes there and the function is differentiable there. -/
theorem isCriticalPoint_iff_gradient_eq_zero (f : E → ℝ) (x : E) :
    IsCriticalPoint ℝ f x ↔ gradient f x = 0 ∧ DifferentiableAt ℝ f x := by
  constructor
  · intro h
    exact ⟨h.gradient_eq_zero, h.differentiableAt⟩
  · rintro ⟨hzero, hdiff⟩
    have hgrad : HasGradientAt f 0 x := by
      simpa only [hzero] using hdiff.hasGradientAt
    apply (isCriticalPoint_iff_hasFDerivAt_zero ℝ f x).2
    simpa only [map_zero] using hasGradientAt_iff_hasFDerivAt.mp hgrad

end

/-- For a real-valued function on a complete real inner-product space, the zero map is a
Fréchet derivative at a local minimizer on an open set containing the point, provided the
function is differentiable there. -/
theorem hasFDerivAt_zero_of_isLocalMinOn [CompleteSpace E]
    (D : Set E) (f : E → ℝ) (xStar : E)
    (hD_open : IsOpen D) (hxStar : xStar ∈ D) (hdiff : DifferentiableAt ℝ f xStar)
    (hmin : IsLocalMinOn f D xStar) :
    HasFDerivAt f (0 : E →L[ℝ] ℝ) xStar := by
  have hlocal : IsLocalMin f xStar := hmin.isLocalMin (hD_open.mem_nhds hxStar)
  have hfderiv0 : fderiv ℝ f xStar = 0 := hlocal.hasFDerivAt_eq_zero hdiff.hasFDerivAt
  simpa only [hfderiv0] using hdiff.hasFDerivAt

end ReasLib

/-- On a complete real inner-product space, a real-valued function has zero gradient at a local
minimizer on an open set containing the point if the function is differentiable there. -/
theorem gradient_eq_zero_of_isLocalMinOn [CompleteSpace E]
    (D : Set E) (f : E → ℝ) (xStar : E)
    (hD_open : IsOpen D) (hxStar : xStar ∈ D) (hdiff : DifferentiableAt ℝ f xStar)
    (hmin : IsLocalMinOn f D xStar) :
    gradient f xStar = 0 :=
  ((ReasLib.isCriticalPoint_iff_hasFDerivAt_zero ℝ f xStar).2
    (ReasLib.hasFDerivAt_zero_of_isLocalMinOn D f xStar hD_open hxStar hdiff hmin)).gradient_eq_zero

end
