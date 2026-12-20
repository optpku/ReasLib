/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# Gradients of local inverse representations

For a function `φ` on a real Hilbert space, consider the expression
`z ↦ inner ℝ (G z) z - φ (G z)`. At a point `y` where the gradient of
`φ` at `G y` equals `y`, this expression has gradient `G y` provided
`G` is continuous at `y` and its displacement is bounded by a constant
times `‖z - y‖` locally. The first-order terms involving the displacement
of `G` cancel. The module also gives a neighborhood version for a function
locally equal to this expression when `G` is a right inverse to the
gradient field of `φ` there.
-/

public section

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The representative `z ↦ inner ℝ (G z) z - φ (G z)` has gradient `G y` at `y`
if `φ` has gradient `H (G y)` at `G y`, `G` is continuous at `y`, and the
displacement `G z - G y` is locally `O(z - y)`. The inverse-point identity
`H (G y) = y` identifies the gradient of `φ` at `G y` with `y`. -/
theorem hasGradientAt_inner_sub_comp_of_inversePoint
    (φ : E → ℝ) (G H : E → E) (y : E)
    (hφ : HasGradientAt φ (H (G y)) (G y))
    (hG : ContinuousAt G y)
    (hGbig : (fun z ↦ G z - G y) =O[𝓝 y] fun z ↦ z - y)
    (hright : H (G y) = y) :
    HasGradientAt (fun z ↦ inner ℝ (G z) z - φ (G z)) (G y) y := by
  rw [hright] at hφ
  have hrem :
      (fun z ↦ φ (G z) - φ (G y) - inner ℝ y (G z - G y)) =o[𝓝 y]
        (fun z ↦ z - y) := by
    have hpull :
        (fun z ↦ φ (G z) - φ (G y) - inner ℝ y (G z - G y)) =o[𝓝 y]
          (fun z ↦ G z - G y) :=
      (hasGradientAt_iff_isLittleO.mp hφ).comp_tendsto hG
    exact hpull.trans_isBigO hGbig
  have hcross :
      (fun z ↦ inner ℝ (G z - G y) (z - y)) =o[𝓝 y] (fun z ↦ z - y) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hsmall : ∀ᶠ z in 𝓝 y, ‖G z - G y‖ < c := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hG c hc)
    filter_upwards [hsmall] with z hz
    exact (norm_inner_le_norm (𝕜 := ℝ) (G z - G y) (z - y)).trans
      (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _))
  apply hasGradientAt_iff_isLittleO.mpr
  refine (hcross.sub hrem).congr_left fun z ↦ ?_
  simp only [inner_sub_left, inner_sub_right, real_inner_comm (G z) y,
    real_inner_comm (G y) y]
  ring

/-- Suppose `φ` has gradient `H x` near `x₀` and `G` tends to `x₀` at `y₀`.
If, near `y₀`, `G` is continuous at each point `y`, its displacement `G z - G y`
is locally `O(z - y)`, and `H (G y) = y`, then a function `φStar` locally
represented by `y ↦ inner ℝ (G y) y - φ (G y)` has gradient `G y` near `y₀`. -/
theorem eventually_hasGradientAt_of_localInverseRepresentation
    (φ φStar : E → ℝ) (G H : E → E) (x₀ y₀ : E)
    (hφ : ∀ᶠ x in 𝓝 x₀, HasGradientAt φ (H x) x)
    (hG : Tendsto G (𝓝 y₀) (𝓝 x₀))
    (hcont : ∀ᶠ y in 𝓝 y₀, ContinuousAt G y)
    (hGbig : ∀ᶠ y in 𝓝 y₀, (fun z ↦ G z - G y) =O[𝓝 y] fun z ↦ z - y)
    (hright : ∀ᶠ y in 𝓝 y₀, H (G y) = y)
    (hrepr : ∀ᶠ y in 𝓝 y₀, φStar y = inner ℝ (G y) y - φ (G y)) :
    ∀ᶠ y in 𝓝 y₀, HasGradientAt φStar (G y) y := by
  have hφG : ∀ᶠ y in 𝓝 y₀, HasGradientAt φ (H (G y)) (G y) :=
    hG.eventually hφ
  filter_upwards [hφG, hcont, hGbig, hright, hrepr.eventually_nhds] with
    y hφy hconty hbigy hrighty hrepry
  have hgradient :=
    hasGradientAt_inner_sub_comp_of_inversePoint φ G H y hφy hconty hbigy hrighty
  exact hgradient.congr_of_eventuallyEq hrepry
