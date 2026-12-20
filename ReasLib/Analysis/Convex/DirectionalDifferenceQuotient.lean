/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Jensen
public import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.Convex.Slope

/-!
# Directional difference quotients of convex functions

For functions with values in `(-∞, +∞]`, the directional difference
quotient compares the value at the end of a positive step along a ray
with the base value. When both endpoints lie in the effective domain,
it agrees with the ordinary real difference quotient. For a Jensen-convex
function and a base point in its effective domain, the quotient is
nondecreasing in the step size.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

universe u

namespace ERealFunction

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- The directional difference quotient of an `]-∞,+∞]`-valued function along the ray
`x + α • y`, viewed as a function of the positive scalar `α`. -/
noncomputable def directionalDifferenceQuotient
    (f : H → Set.Ioi (⊥ : EReal)) (x y : H) : Set.Ioi (0 : ℝ) → EReal :=
  fun α ↦ ((f (x + (α : ℝ) • y) : EReal) - (f x : EReal)) / (α : ℝ)

/-- If the base point and the endpoint on the ray are in the effective domain, the directional
difference quotient is the extended-real cast of the quotient of the finite real values. -/
theorem directionalDifferenceQuotient_eq_coe_toReal_of_mem_effectiveDomain
    (f : H → Set.Ioi (⊥ : EReal)) {x y : H}
    (hx : x ∈ effectiveDomain f) (a : Set.Ioi (0 : ℝ))
    (ha : x + (a : ℝ) • y ∈ effectiveDomain f) :
    directionalDifferenceQuotient f x y a =
      ((((f (x + (a : ℝ) • y) : EReal).toReal - (f x : EReal).toReal) / (a : ℝ) : ℝ) : EReal) := by
  rw [EReal.coe_div, EReal.coe_sub,
    EReal.coe_toReal (mem_effectiveDomain_iff.mp ha).ne (f (x + (a : ℝ) • y)).property.ne',
    EReal.coe_toReal (mem_effectiveDomain_iff.mp hx).ne (f x).property.ne']
  rfl

/-- For an `]-∞,+∞]`-valued function that is Jensen convex on its effective domain, the
directional difference quotient based at a point of that domain is nondecreasing in the
positive step size. -/
theorem directionalDifferenceQuotient_monotone
    (f : H → Set.Ioi (⊥ : EReal))
    (hconv : IsConvexOn f (effectiveDomain f))
    {x : H} (hx : x ∈ effectiveDomain f) (y : H) :
    Monotone (directionalDifferenceQuotient f x y) := by
  intro α β hαβ
  have hα : 0 < (α : ℝ) := α.property
  have hβ : 0 < (β : ℝ) := β.property
  have hle : (α : ℝ) ≤ (β : ℝ) := hαβ
  by_cases htop : (f (x + (β : ℝ) • y) : EReal) = ⊤
  · have hquot : directionalDifferenceQuotient f x y β = ⊤ := by
      rw [directionalDifferenceQuotient, htop, EReal.top_sub (mem_effectiveDomain_iff.mp hx).ne,
        EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hβ) (EReal.coe_ne_top _)]
    rw [hquot]
    exact le_top
  · have hβdom : x + (β : ℝ) • y ∈ effectiveDomain f :=
      mem_effectiveDomain_iff.mpr (lt_of_le_of_ne le_top htop)
    let ray : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x (x + y)
    have hray (t : ℝ) : ray t = x + t • y := by
      simp [ray, AffineMap.lineMap_apply_module', add_comm]
    let steps : Set ℝ := ray ⁻¹' effectiveDomain f
    have hsteps : _root_.ConvexOn ℝ steps (fun t ↦ (f (ray t) : EReal).toReal) :=
      hconv.toReal_convexOn_effectiveDomain.comp_affineMap ray
    have hzero : (0 : ℝ) ∈ steps := by
      change ray 0 ∈ effectiveDomain f
      simpa only [hray, zero_smul, add_zero] using hx
    have hβstep : (β : ℝ) ∈ steps := by
      change ray β ∈ effectiveDomain f
      rwa [hray]
    have hαstep : (α : ℝ) ∈ steps :=
      hsteps.1.ordConnected.out hzero hβstep ⟨hα.le, hle⟩
    have hαdom : x + (α : ℝ) • y ∈ effectiveDomain f := by
      change ray α ∈ effectiveDomain f at hαstep
      rwa [hray] at hαstep
    rw [directionalDifferenceQuotient_eq_coe_toReal_of_mem_effectiveDomain f hx α hαdom,
      directionalDifferenceQuotient_eq_coe_toReal_of_mem_effectiveDomain f hx β hβdom,
      EReal.coe_le_coe_iff]
    simpa only [hray, zero_smul, add_zero, sub_zero] using
      hsteps.secant_mono hzero hαstep hβstep hα.ne' hβ.ne' hle

end ERealFunction
