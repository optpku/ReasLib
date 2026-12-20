/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lorentz energy

This module defines the Lorentz energy in positive and negative coordinates.
-/

universe u

namespace Lorentz

/-- The Lorentz energy `P ^ 2 - ‖N‖ ^ 2` of a point `(P, N)`. -/
def energy {H0 : Type u} [Norm H0] (x : ℝ × H0) : ℝ :=
  x.1 ^ 2 - ‖x.2‖ ^ 2

/-- The Lorentz energy in product coordinates. -/
theorem energy_apply {H0 : Type u} [Norm H0] (P : ℝ) (N : H0) :
    energy (P, N) = P ^ 2 - ‖N‖ ^ 2 := by
  rfl

/-- The negative squared norm plus the product `t * s` equals the difference
of the squared half-sum and the sum of the squared norm and squared half-difference. -/
theorem neg_norm_sq_add_mul_eq_sub_sq {H : Type u} [Norm H] (v : H) (s t : ℝ) :
    -(‖v‖ ^ 2) + t * s =
      ((t + s) / 2) ^ 2 - (‖v‖ ^ 2 + ((t - s) / 2) ^ 2) := by
  -- Expanding both shifted squares reduces the claim to a polynomial identity over `ℝ`.
  ring

/-- The second coordinate of an affine half-line is 1-Lipschitz in the real parameter
when the second coordinate of its direction has norm at most one. -/
theorem affine_halfLine_norm_sub_le_abs_sub {H : Type u}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {z v : ℝ × H}
    (hv : ‖v.2‖ ≤ 1) {p q : ℝ} :
    ‖(z.2 + p • v.2) - (z.2 + q • v.2)‖ ≤ |p - q| := by
  calc
    ‖(z.2 + p • v.2) - (z.2 + q • v.2)‖ = ‖(p - q) • v.2‖ := by
      congr 1
      module
    _ = |p - q| * ‖v.2‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |p - q| := by
      exact mul_le_of_le_one_right (abs_nonneg _) hv

/-- If the second coordinates of the base point and direction have norms at most
`1 / 64`, then at each parameter `p ≤ 1 / 2` the affine second coordinate has norm
at most `1 - p`. Thus `(p, z.2 + p • v.2)` lies in the backward Lorentz cone
with vertex `(1, 0)`. -/
theorem affine_halfLine_mem_pastCone_of_small_base {H : Type u}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {z v : ℝ × H}
    (hz : ‖z.2‖ ≤ 1 / 64) (hv : ‖v.2‖ ≤ 1 / 64) {p : ℝ}
    (hp : p ≤ 1 / 2) :
    ‖z.2 + p • v.2‖ ≤ 1 - p := by
  by_cases hpn : p ≤ 0
  · calc
      ‖z.2 + p • v.2‖ ≤ ‖z.2‖ + ‖p • v.2‖ := norm_add_le _ _
      _ ≤ 1 / 64 + |p| * (1 / 64) := by
        simp only [norm_smul, Real.norm_eq_abs]
        gcongr
      _ ≤ 1 - p := by
        rw [abs_of_nonpos hpn]
        nlinarith
  · have hpp : 0 ≤ p := le_of_not_ge hpn
    calc
      ‖z.2 + p • v.2‖ ≤ ‖z.2‖ + ‖p • v.2‖ := norm_add_le _ _
      _ ≤ 1 / 64 + p * (1 / 64) := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpp]
        gcongr
      _ ≤ 1 - p := by nlinarith

end Lorentz
