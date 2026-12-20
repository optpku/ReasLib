/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs

set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {M : Type*}

theorem potential_density (n : ℕ) {tau : ℝ} (htau : 0 < tau) (f : M → ℝ) :
    perelmanPotential n tau (DifferentialGeometry.Analysis.Entropy.Perelman.perelmanDensity n tau f) = f := by
  funext x
  have hpref := (prefactor_pos n htau).ne'
  simp only [perelmanPotential, DifferentialGeometry.Analysis.Entropy.Perelman.perelmanDensity]
  rw [mul_div_cancel_left₀ _ hpref, Real.log_exp, neg_neg]

theorem perelmanDensity_injective (n : ℕ) {tau : ℝ} (htau : 0 < tau) :
    Function.Injective (DifferentialGeometry.Analysis.Entropy.Perelman.perelmanDensity (M := M) n tau) := by
  intro f g h
  have hh := congrArg (perelmanPotential n tau) h
  simpa only [potential_density n htau] using hh

end DifferentialGeometry.PDE.RicciFlow.Entropy
