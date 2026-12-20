/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {M : Type*}

theorem perelmanDensity_eq_exp_log (n : ℕ) {t : ℝ} (ht : 0 < t) (f : M → ℝ) :
    DifferentialGeometry.Analysis.Entropy.Perelman.perelmanDensity n t f = fun x =>
      Real.exp (-f x - (n : ℝ) / 2 * Real.log t - (n : ℝ) / 2 * Real.log (4 * Real.pi)) := by
  funext x
  change DifferentialGeometry.Analysis.Entropy.Perelman.perelmanDensityPrefactor n t * Real.exp (-f x) = _
  rw [← Real.exp_log (prefactor_pos n ht), ← Real.exp_add, log_prefactor n ht,
    Real.log_mul (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht.ne']
  congr 1
  ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
