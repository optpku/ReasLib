/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential.ContDiff
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The Clarke differential of a smooth scalar field

For a real-valued function on a real Hilbert space that is `C¹` at a point,
the Clarke differential there is the singleton consisting of the Fréchet
derivative. Under the Riesz identification this functional is represented by
the gradient. The module gives singleton and membership formulations for both
pointwise and global `C¹` hypotheses.
-/

public section

open InnerProductSpace
open scoped ClarkeDifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If a scalar field on a real Hilbert space is `C¹` at `x`, its Clarke differential is the
singleton consisting of the gradient functional under the Fréchet-Riesz identification
`fderiv ℝ f x = toDual ℝ E (gradient f x)`. -/
theorem clarkeDifferential_eq_singleton_gradient_of_contDiffAt
    (f : E → ℝ) (x : E) (hf : ContDiffAt ℝ 1 f x) :
    (∂ᶜ f) x =
      ({toDual ℝ E (gradient f x)} : Set (StrongDual ℝ E)) := by
  rw [toDual_gradient]
  exact clarkeDifferential_eq_singleton_fderiv_of_contDiffAt f x hf

/-- For a globally `C¹` scalar field on a real Hilbert space, its Clarke differential at
`x` is the singleton consisting of the Riesz functional of its gradient there. -/
theorem clarkeDifferential_eq_singleton_gradient_of_contDiff
    (f : E → ℝ) (x : E) (hf : ContDiff ℝ 1 f) :
    (∂ᶜ f) x =
      ({toDual ℝ E (gradient f x)} : Set (StrongDual ℝ E)) := by
  simpa using clarkeDifferential_eq_singleton_gradient_of_contDiffAt f x hf.contDiffAt

/-- If a scalar field on a real Hilbert space is `C¹` at `x`, membership in `∂ᶜ f(x)` is
equivalent to being the gradient functional `toDual ℝ E (gradient f x)`. -/
theorem mem_clarkeDifferential_iff_eq_gradient_of_contDiffAt
    (f : E → ℝ) (x : E) (ξ : StrongDual ℝ E) (hf : ContDiffAt ℝ 1 f x) :
    ξ ∈ (∂ᶜ f) x ↔
      ξ = toDual ℝ E (gradient f x) := by
  rw [toDual_gradient]
  exact mem_clarkeDifferential_iff_eq_fderiv_of_contDiffAt f x ξ hf

/-- For a globally `C¹` function on a real Hilbert space, membership in `∂ᶜ f(x)` is equivalent
to being the gradient functional `toDual ℝ E (gradient f x)`. -/
theorem mem_clarkeDifferential_iff_eq_gradient_of_contDiff
    (f : E → ℝ) (x : E) (ξ : StrongDual ℝ E) (hf : ContDiff ℝ 1 f) :
    ξ ∈ (∂ᶜ f) x ↔
      ξ = toDual ℝ E (gradient f x) := by
  simpa using mem_clarkeDifferential_iff_eq_gradient_of_contDiffAt f x ξ hf.contDiffAt
