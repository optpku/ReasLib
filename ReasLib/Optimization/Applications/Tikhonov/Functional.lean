/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The generalized Tikhonov functional

Given a continuous linear forward map `K` and datum `g`, the generalized
Tikhonov functional combines a discrepancy `ρ (K f, g)` with the penalty
`J f` weighted by a real parameter `α`. The discrepancy and penalty are
real-valued functions supplied independently of the forward map.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 2.
-/

public section

noncomputable section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}

section Objective

variable [NormedField 𝕜]
variable [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]

/-- The generalized Tikhonov functional `f ↦ ρ (K f, g) + α * J f` for a bounded linear
operator `K`, datum `g`, discrepancy functional `ρ`, penalty functional `J`, and parameter
`α`. -/
@[expose] def generalizedTikhonovFunctional
    (K : H₁ →L[𝕜] H₂) (g : H₂) (ρ : H₂ × H₂ → ℝ) (J : H₁ → ℝ) (α : ℝ) : H₁ → ℝ :=
  fun f ↦ ρ (K f, g) + α * J f

/-- The generalized Tikhonov functional at `f` is the discrepancy between `K f` and `g`
plus the penalty `J f` weighted by `α`. -/
theorem generalizedTikhonovFunctional_def
    (K : H₁ →L[𝕜] H₂) (g : H₂) (ρ : H₂ × H₂ → ℝ) (J : H₁ → ℝ) (α : ℝ) (f : H₁) :
    K.generalizedTikhonovFunctional g ρ J α f = ρ (K f, g) + α * J f := by
  -- Unfold the objective at `f`; the two sides are definitionally equal.
  rfl

end Objective

end ContinuousLinearMap
