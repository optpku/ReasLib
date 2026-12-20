/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative.Convex
import ReasLib.Analysis.Normed.Normalize
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear growth from positive directional derivatives

For a convex real function on a finite-dimensional normed space that is
locally Lipschitz at the base point, strict positivity of the right directional
derivative in every nonzero direction gives a global lower bound of the
form `δ * ‖x - xStar‖ ≤ f x - f xStar` with `δ > 0`. The uniform
constant comes from minimizing the directional derivative on the unit sphere.
The module also gives local formulations in terms of two-sided line derivatives.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 14.
-/

public section

namespace ReasLib

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- For a whole-space convex function on a finite-dimensional real normed space, local Lipschitz
continuity and strict positivity of all nonzero right directional derivatives at `xStar` imply a
uniform global linear lower bound for the increment from `xStar`. -/
theorem exists_linearGrowth_of_pos_oneSidedDirectionalDeriv
    (f : X → ℝ) (xStar : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_local : LocallyLipschitzAt f xStar)
    (h_pos : ∀ d : X, d ≠ 0 → 0 < oneSidedDirectionalDeriv f xStar d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, δ * ‖x - xStar‖ ≤ f x - f xStar := by
  by_cases hsphere : (Metric.sphere (0 : X) 1).Nonempty
  · -- The Clarke comparison gives continuity of the right derivative in the direction.
    have hcont : Continuous (fun d ↦ oneSidedDirectionalDeriv f xStar d) := by
      obtain ⟨K, hK⟩ := clarkeDirectionalDerivative_lipschitz f xStar h_local
      simpa only [clarkeDirectionalDerivReal_eq_oneSided_of_convexOn f xStar _ h_convex h_local]
        using hK.continuous
    obtain ⟨dMin, hdMin, hmin⟩ :=
      (isCompact_sphere (0 : X) 1).exists_isMinOn hsphere hcont.continuousOn
    refine ⟨oneSidedDirectionalDeriv f xStar dMin,
      h_pos dMin (ne_zero_of_mem_unit_sphere ⟨dMin, hdMin⟩), ?_⟩
    intro x
    by_cases hx : x = xStar
    · subst x
      simp
    · have hne : x - xStar ≠ 0 := sub_ne_zero.mpr hx
      let d := NormedSpace.normalize (x - xStar)
      have hd : d ∈ Metric.sphere (0 : X) 1 := NormedSpace.normalize_mem_unitSphere hne
      have hr : 0 < ‖x - xStar‖ := norm_pos_iff.mpr hne
      have hsecant := oneSidedDirectionalDeriv_le_secant_along_ray_of_convexOn
        f xStar d h_convex hr
      have hxray : xStar + ‖x - xStar‖ • d = x := by
        change xStar + ‖x - xStar‖ • NormedSpace.normalize (x - xStar) = x
        rw [NormedSpace.norm_smul_normalize, add_comm xStar, sub_add_cancel]
      rw [hxray] at hsecant
      exact (le_div_iff₀ hr).mp ((hmin hd).trans hsecant)
  · -- A nonzero displacement would normalize to an element of the empty sphere.
    refine ⟨1, zero_lt_one, ?_⟩
    intro x
    have hx : x = xStar := by
      by_contra hne
      exact hsphere ⟨NormedSpace.normalize (x - xStar),
        NormedSpace.normalize_mem_unitSphere (sub_ne_zero.mpr hne)⟩
    subst x
    simp

/-- A convex real-valued function on a finite-dimensional real normed space has local linear
growth from `xStar` if it is Lipschitz on a positive-radius closed ball centered there and its
two-sided line derivative exists and is strictly positive in every nonzero direction. -/
theorem exists_linearGrowth_near_of_pos_lineDeriv
    (f : X → ℝ)
    (xStar : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_lipschitz :
      ∃ ε : ℝ, 0 < ε ∧ ∃ K : NNReal, LipschitzOnWith K f (Metric.closedBall xStar ε))
    (h_line : ∀ d : X, d ≠ 0 → HasLineDerivAt ℝ f (lineDeriv ℝ f xStar d) xStar d)
    (h_pos : ∀ d : X, d ≠ 0 → 0 < lineDeriv ℝ f xStar d) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ x : X, ‖x - xStar‖ < ε → δ * ‖x - xStar‖ ≤ f x - f xStar := by
  obtain ⟨ε, hε, K, hK⟩ := h_lipschitz
  have h_local : LocallyLipschitzAt f xStar :=
    locallyLipschitzAt_of_closedBall ⟨ε, hε, hK⟩
  have h_right_pos (d : X) (hd : d ≠ 0) : 0 < oneSidedDirectionalDeriv f xStar d := by
    rw [(h_line d hd).oneSidedDirectionalDeriv_eq]
    exact h_pos d hd
  obtain ⟨δ, hδ, hgrowth⟩ :=
    exists_linearGrowth_of_pos_oneSidedDirectionalDeriv f xStar h_convex h_local h_right_pos
  exact ⟨δ, ε, hδ, hε, fun x _ ↦ hgrowth x⟩

/-- A convex real-valued function on a finite-dimensional real normed space has local linear
growth from `xStar` if it is locally Lipschitz there and its two-sided line derivative exists
and is strictly positive in every nonzero direction. -/
theorem exists_linearGrowth_near_of_pos_lineDeriv_of_locallyLipschitzAt
    (f : X → ℝ)
    (xStar : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_local : LocallyLipschitzAt f xStar)
    (h_line : ∀ d : X, d ≠ 0 → HasLineDerivAt ℝ f (lineDeriv ℝ f xStar d) xStar d)
    (h_pos : ∀ d : X, d ≠ 0 → 0 < lineDeriv ℝ f xStar d) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ x : X, ‖x - xStar‖ < ε → δ * ‖x - xStar‖ ≤ f x - f xStar :=
  exists_linearGrowth_near_of_pos_lineDeriv
    f xStar h_convex (locallyLipschitzAt_iff.mp h_local) h_line h_pos

end ReasLib
