/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Ring

/-!
# Little-o estimates from norm inequalities

A remainder bounded by a multiple of its own norm plus an error inherits the
error's little-o estimate when the multiplier is less than one. The factor
`1 - q` can be absorbed into the tolerance. The module also transfers
little-o estimates from a scalar envelope along any filter, or from two
remainders whose norms bound a third near zero.
-/

public section

open Filter
open scoped Topology

universe u

namespace LocalCutoff.GraphTransform

variable {Y : Type u} [NormedAddCommGroup Y]

/-- If `q < 1`, an eventual inequality `‖R h‖ ≤ q * ‖R h‖ + ‖e h‖`
and an error `e =o[𝓝 0] (fun h ↦ h)` imply the same little-o estimate for `R`. -/
theorem isLittleO_of_norm_le_mul_self_add_bridge
    {R e : ℝ → Y} {q : ℝ} (hq : q < 1)
    (hineq : ∀ᶠ h in 𝓝 0, ‖R h‖ ≤ q * ‖R h‖ + ‖e h‖)
    (he : e =o[𝓝 0] (fun h : ℝ ↦ h)) :
    R =o[𝓝 0] (fun h : ℝ ↦ h) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hgap : 0 < (1 - q) * ε := mul_pos (sub_pos.mpr hq) hε
  filter_upwards [hineq, Asymptotics.isLittleO_iff.mp he hgap] with h hR heh
  have habsorbed : (1 - q) * ‖R h‖ ≤ ‖e h‖ := by
    nlinarith
  nlinarith [norm_nonneg (R h), norm_nonneg h]

/-- Along any filter, an eventual scalar envelope that is little-o of a comparison
scale also controls a vector-valued remainder in the same little-o sense. -/
theorem isLittleO_of_norm_le_of_isLittleO_bridge
    {α : Type*} {R : α → Y} {a b : α → ℝ}
    {l : Filter α} (hR : ∀ᶠ x in l, ‖R x‖ ≤ a x)
    (ha : a =o[l] b) :
    R =o[l] b := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hR, Asymptotics.isLittleO_iff.mp ha hε] with x hx hax
  exact hx.trans ((le_abs_self (a x)).trans hax)

/-- An eventual norm recurrence `‖R h‖ ≤ q * ‖S h‖ + ‖e h‖` transfers
little-o control of `S` and `e` relative to `h` at zero to `R`, for any real `q`. -/
theorem isLittleO_of_norm_le_const_mul_add
    {R S e : ℝ → Y} {q : ℝ}
    (hineq : ∀ᶠ h in 𝓝 0, ‖R h‖ ≤ q * ‖S h‖ + ‖e h‖)
    (hS : S =o[𝓝 0] (fun h : ℝ ↦ h))
    (he : e =o[𝓝 0] (fun h : ℝ ↦ h)) :
    R =o[𝓝 0] (fun h : ℝ ↦ h) := by
  have hSnorm : (fun h : ℝ ↦ ‖S h‖) =o[𝓝 0] (fun h : ℝ ↦ h) :=
    hS.norm_left
  have hqS : (fun h : ℝ ↦ |q| * ‖S h‖) =o[𝓝 0] (fun h : ℝ ↦ h) :=
    hSnorm.const_mul_left |q|
  have henorm : (fun h : ℝ ↦ ‖e h‖) =o[𝓝 0] (fun h : ℝ ↦ h) :=
    he.norm_left
  have hsum :
      (fun h : ℝ ↦ |q| * ‖S h‖ + ‖e h‖) =o[𝓝 0] (fun h : ℝ ↦ h) :=
    hqS.add henorm
  have hbound : ∀ᶠ h in 𝓝 0,
      ‖R h‖ ≤ |q| * ‖S h‖ + ‖e h‖ := by
    filter_upwards [hineq] with h hh
    calc
      ‖R h‖ ≤ q * ‖S h‖ + ‖e h‖ := hh
      _ ≤ |q| * ‖S h‖ + ‖e h‖ := by
        exact add_le_add_left
          (mul_le_mul_of_nonneg_right (le_abs_self q) (norm_nonneg (S h))) _
  exact isLittleO_of_norm_le_of_isLittleO_bridge hbound hsum

end LocalCutoff.GraphTransform
