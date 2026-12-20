/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.NormNum

/-!
# The squared norm in ℓ²

For a square-summable family in a normed additive group, its squared ℓ² norm is
the sum, expressed as a `tsum`, of the squared coordinate norms. This is the
exponent-two specialization of the general ℓᵖ norm formula.
-/

public section

open scoped ENNReal

/-- The squared norm in ℓ² is the sum of the squared coordinate norms. -/
theorem lp.norm_sq_eq_tsum {ι E : Type*} [NormedAddCommGroup E]
    (v : lp (fun _ : ι ↦ E) 2) : ‖v‖ ^ 2 = ∑' k, ‖v k‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v
