/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.DirectionalDerivative.Right
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Subgradients and right directional derivatives

For a real-valued convex function on a whole normed space, a continuous linear
functional is a subgradient at a point exactly when its evaluation in each direction
is bounded above by the right directional derivative there. The forward implication
passes the supporting inequality to the limit of positive-step slopes. The reverse
implication uses the direction from the base point to an arbitrary test point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

public section

open Filter Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For a real-valued convex function on the whole space, a continuous linear functional is a
subgradient at `x` exactly when its evaluation in every direction is at most the right
directional derivative at `x`. -/
lemma mem_subdifferential_iff_le_oneSidedDirectionalDeriv_of_convexOn
    (f : X → ℝ)
    (x : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    (ξ : StrongDual ℝ X) :
    ξ ∈ subdifferentialAt f x ↔ ∀ d : X, ξ d ≤ oneSidedDirectionalDeriv f x d := by
  constructor
  · intro hξ d
    let g : ℝ → ℝ := fun t ↦ f (x + t • d)
    have hderiv : HasDerivWithinAt g (oneSidedDirectionalDeriv f x d) (Ici 0) 0 :=
      convex_hasOneSidedDirectionalDerivAt_along_ray f x d h_convex
    have hlimit : Tendsto (slope g 0) (nhdsWithin (0 : ℝ) (Ioi 0))
        (𝓝 (oneSidedDirectionalDeriv f x d)) := by
      rw [← Ici_sdiff_left]
      exact hasDerivWithinAt_iff_tendsto_slope.mp hderiv
    -- Pass the affine support bound on positive secants to the right derivative.
    refine ge_of_tendsto hlimit (eventually_nhdsWithin_iff.mpr ?_)
    exact Eventually.of_forall fun t ht ↦ by
      have ht_pos : 0 < t := ht
      have hsupport : f (x + t • d) ≥ f x + t * ξ d := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, map_smul] using
          (mem_subdifferentialAt_iff f x ξ).1 hξ (x + t • d)
      have hquot : ξ d ≤ (f (x + t • d) - f x) / t :=
        (le_div_iff₀ ht_pos).2 (by linarith)
      simpa [g, slope_def_field] using hquot
  · intro hξ
    rw [mem_subdifferentialAt_iff]
    intro y
    let d : X := y - x
    have hdir : ξ d ≤ oneSidedDirectionalDeriv f x d := hξ d
    have hsecant :
        oneSidedDirectionalDeriv f x d ≤ (f (x + (1 : ℝ) • d) - f x) / (1 : ℝ) :=
      oneSidedDirectionalDeriv_le_secant_along_ray_of_convexOn f x d h_convex zero_lt_one
    have hquot : ξ d ≤ f y - f x := by
      calc
        ξ d ≤ oneSidedDirectionalDeriv f x d := hdir
        _ ≤ (f (x + (1 : ℝ) • d) - f x) / (1 : ℝ) := hsecant
        _ = f y - f x := by
          simp [d]
    -- Evaluate the secant estimate at `t = 1` and expand `d = y - x`.
    have hy' : ξ (y - x) ≤ f y - f x := by
      simpa [d] using hquot
    linarith
