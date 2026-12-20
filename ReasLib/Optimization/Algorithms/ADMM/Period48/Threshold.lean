/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Critical multiplier factor for the period-48 construction

The multiplier threshold used by the consensus ADMM counterexamples is
the exact real quotient `542407991247 / 287451196000`. This module records
the quotient and proves its positivity.
-/

@[expose] public section

namespace ConsensusADMM

/-- The critical multiplier step size for the period-48 consensus ADMM counterexamples. -/
noncomputable def criticalFactor : ℝ :=
  542407991247 / 287451196000

/-- The critical multiplier factor equals its defining rational quotient. -/
theorem criticalFactor_eq :
    criticalFactor = 542407991247 / 287451196000 := by
  -- Unfold the named threshold to its defining rational quotient.
  rfl

/-- The critical multiplier factor is positive. -/
theorem criticalFactor_pos : 0 < criticalFactor := by
  -- Rewrite to the explicit quotient, whose numerator and denominator are positive.
  rw [criticalFactor_eq]
  norm_num

end ConsensusADMM
