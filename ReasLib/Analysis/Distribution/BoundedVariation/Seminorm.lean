/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Normed
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# The total-variation seminorm on `BV(Ω)`

Distributional total variation is finite on `BV(Ω)`, so it takes real
values there via `EReal.toReal`. Subadditivity and absolute homogeneity
give the real seminorm `BV.tvSeminorm`.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

namespace BV

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

/-- The real-valued distributional total variation on `BV(Ω)` is the restriction of
the total variation on `L¹(Ω)`, converted to a real number by `EReal.toReal`. -/
@[expose]
def totalVariation (u : BV(Ω)) : ℝ :=
  (VariationalRegularization.totalVariation u.toL1).toReal

/-- The total variation of a `BV(Ω)` element is the real value of the distributional total
variation of its underlying `L¹(Ω)` function. -/
theorem totalVariation_def (u : BV(Ω)) :
    u.totalVariation = (VariationalRegularization.totalVariation u.toL1).toReal := by
  rfl

/-- Real-valued total variation on `BV(Ω)` is absolutely homogeneous under real scalar
multiplication. -/
theorem totalVariation_smul (a : ℝ) (u : BV(Ω)) :
    totalVariation (a • u) = ‖a‖ * totalVariation u := by
  simpa only [totalVariation_def, BV.toL1_smul] using BV.totalVariation_toReal_smul a u

/-- The seminorm on `BV(Ω)` induced by real-valued distributional total variation. -/
@[expose]
def tvSeminorm : Seminorm ℝ (BV(Ω)) :=
  Seminorm.of totalVariation (by
    simpa only [totalVariation_def] using (BV.totalVariation_toReal_add_le (Ω := Ω)))
    totalVariation_smul

/-- Evaluating the total-variation seminorm at a `BV(Ω)` element gives its real-valued total
variation. -/
theorem tvSeminorm_apply (u : BV(Ω)) :
    tvSeminorm u = totalVariation u := by
  rfl

end BV

end VariationalRegularization
