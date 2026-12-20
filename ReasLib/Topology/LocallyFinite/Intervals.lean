/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Local finiteness of integer unit intervals

The closed intervals `[z, z + 1]` in the real line, indexed by integers `z`, form a
locally finite family. Each real point has a bounded neighborhood, and only
finitely many integer left endpoints can give intervals meeting that neighborhood.
-/

public section

open Filter

/-- The closed unit intervals with integer endpoints form a locally finite family in ℝ. -/
theorem Real.locallyFinite_Icc_intCast_add_one :
    LocallyFinite (fun z : ℤ ↦ Set.Icc (z : ℝ) (z + 1)) := by
  refine locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop ?_
  exact tendsto_atBot_add_const_right atBot (1 : ℝ) (tendsto_intCast_atBot_iff.2 tendsto_id)
