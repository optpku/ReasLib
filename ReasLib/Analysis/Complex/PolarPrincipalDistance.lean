/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Complex.PolarChord

/-!
# Radial and principal angular separation

If two complex polar points have radii at least `rMin > 0`, their distance
bounds the maximum of the absolute radial difference and `2 * rMin / π`
times the absolute principal representative of the angle difference. The
principal angle accounts for reduction modulo `2π`.
-/

public section

namespace Complex

/-- The principal polar distance is bounded below by both radial separation and angular
separation when both radii are at least `rMin`. -/
theorem polarDistance_ge_max_principal {rMin r₁ r₂ θ₁ θ₂ : ℝ} (hrMin : 0 < rMin)
    (hr₁ : rMin ≤ r₁) (hr₂ : rMin ≤ r₂) :
    max |r₁ - r₂| (2 * rMin / Real.pi *
      |(((θ₁ - θ₂ : ℝ) : Real.Angle).toReal)|) ≤
      ‖(r₁ : ℂ) * Complex.exp (θ₁ * Complex.I) -
        (r₂ : ℂ) * Complex.exp (θ₂ * Complex.I)‖ := by
  have hrad : |r₁ - r₂| ≤
      ‖(r₁ : ℂ) * Complex.exp (θ₁ * Complex.I) -
        (r₂ : ℂ) * Complex.exp (θ₂ * Complex.I)‖ := by
    simpa only [norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one,
      abs_of_pos (lt_of_lt_of_le hrMin hr₁), abs_of_pos (lt_of_lt_of_le hrMin hr₂)] using
      (abs_norm_sub_norm_le
        ((r₁ : ℂ) * Complex.exp (θ₁ * Complex.I))
        ((r₂ : ℂ) * Complex.exp (θ₂ * Complex.I)))
  have hang : 2 * rMin / Real.pi *
      |(((θ₁ - θ₂ : ℝ) : Real.Angle).toReal)| ≤
      ‖(r₁ : ℂ) * Complex.exp (θ₁ * Complex.I) -
        (r₂ : ℂ) * Complex.exp (θ₂ * Complex.I)‖ := by
    exact polar_chord_lower_bound hrMin.le hr₁ hr₂
  exact max_le hrad hang

end Complex
