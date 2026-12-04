/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Trust-region radius update intervals

The admissible next radii depend on the reduction ratio and whether the
trial step reaches the boundary. A rejected trial requires a positive
radius at most the contraction factor times the current radius. A
sufficiently successful boundary trial allows the radius to stay fixed
or grow up to a capped bound. In the remaining case the next radius lies
between the contracted and current radii.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

@[expose] public section

noncomputable section

/-- The admissible set for the next trust-region radius: shrink when
`r < η₁`, expand when `η₂ ≤ r` and the trial step reaches the trust-region boundary, and
otherwise keep the next radius in `[γ₁ Δ, Δ]`. -/
def trustRegionRadiusUpdateSet
    (η1 η2 γ1 γ2 ΔMax Δ r stepNorm : ℝ) : Set ℝ :=
  if r < η1 then
    Set.Ioc (0 : ℝ) (γ1 * Δ)
  else if η2 ≤ r ∧ stepNorm = Δ then
    Set.Icc Δ (min (γ2 * Δ) ΔMax)
  else
    Set.Icc (γ1 * Δ) Δ

/-- A rejected trial contracts the radius by at least the contraction factor. -/
theorem trustRegionRadiusUpdateSet_of_rejection {η₁ η₂ γ₁ γ₂ ΔMax Δ r stepNorm : ℝ}
    (h : r < η₁) :
    trustRegionRadiusUpdateSet η₁ η₂ γ₁ γ₂ ΔMax Δ r stepNorm = Set.Ioc 0 (γ₁ * Δ) := by
  simp [trustRegionRadiusUpdateSet, h]

/-- An accepted trial that does not qualify for expansion keeps the radius in the
interval from the contracted radius to its current value. -/
theorem trustRegionRadiusUpdateSet_of_no_expansion {η₁ η₂ γ₁ γ₂ ΔMax Δ r stepNorm : ℝ}
    (ha : η₁ ≤ r) (he : ¬ (η₂ ≤ r ∧ stepNorm = Δ)) :
    trustRegionRadiusUpdateSet η₁ η₂ γ₁ γ₂ ΔMax Δ r stepNorm = Set.Icc (γ₁ * Δ) Δ := by
  simp [trustRegionRadiusUpdateSet, not_lt.mpr ha, he]

/-- A sufficiently successful boundary trial allows an expansion capped by the overall
radius bound. -/
theorem trustRegionRadiusUpdateSet_of_expansion {η₁ η₂ γ₁ γ₂ ΔMax Δ r stepNorm : ℝ}
    (ha : η₁ ≤ r) (he : η₂ ≤ r) (hb : stepNorm = Δ) :
    trustRegionRadiusUpdateSet η₁ η₂ γ₁ γ₂ ΔMax Δ r stepNorm = Set.Icc Δ (min (γ₂ * Δ) ΔMax) := by
  simp [trustRegionRadiusUpdateSet, not_lt.mpr ha, he, hb]

end
