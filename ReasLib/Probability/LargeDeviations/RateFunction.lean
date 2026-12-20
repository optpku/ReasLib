/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Good rate functions

An extended nonnegative rate function on a topological space is good if it is
lower semicontinuous and every sublevel set at a finite threshold is compact.
The module provides the compactness statement for thresholds expressed directly
in `ℝ≥0∞` and shows that constant functions on compact spaces are good rates.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

public section

open Set
open scoped NNReal ENNReal

universe u

variable {E : Type u} [TopologicalSpace E]

/-- A good rate function is a lower semicontinuous map to `ℝ≥0∞` whose sublevel sets
`I ⁻¹' Iic (a : ℝ≥0∞)` are compact for every finite threshold `a : ℝ≥0`. -/
class IsGoodRateFunction (I : E → ℝ≥0∞) : Prop where
  /-- A good rate function is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous I
  /-- Every finite sublevel set of a good rate function is compact. -/
  isCompact_sublevel : ∀ a : ℝ≥0, IsCompact (I ⁻¹' Iic (a : ℝ≥0∞))

/-- A map to `ℝ≥0∞` is a good rate function exactly when it is lower semicontinuous and
each sublevel set at a finite threshold is compact. -/
theorem isGoodRateFunction_iff (I : E → ℝ≥0∞) :
    IsGoodRateFunction I ↔
      LowerSemicontinuous I ∧ ∀ a : ℝ≥0, IsCompact (I ⁻¹' Iic (a : ℝ≥0∞)) := by
  constructor
  · intro hI
    exact ⟨hI.lowerSemicontinuous, hI.isCompact_sublevel⟩
  · rintro ⟨hI_lsc, hI_compact⟩
    exact ⟨hI_lsc, hI_compact⟩

namespace IsGoodRateFunction

/-- The sublevel set of a good rate function at an extended nonnegative threshold `a`
is compact when `a` is finite. -/
theorem isCompact_sublevel_of_ne_top {I : E → ℝ≥0∞} (hI : IsGoodRateFunction I)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) : IsCompact (I ⁻¹' Iic a) := by
  simpa only [ENNReal.coe_toNNReal ha] using hI.isCompact_sublevel a.toNNReal

/-- Every constant map to `ℝ≥0∞` on a compact space is a good rate function. -/
instance instConst [CompactSpace E] (c : ℝ≥0∞) : IsGoodRateFunction (Function.const E c) where
  lowerSemicontinuous := lowerSemicontinuous_const
  isCompact_sublevel a :=
    (lowerSemicontinuous_const (α := E) (z := c)).isClosed_preimage (a : ℝ≥0∞) |>.isCompact

end IsGoodRateFunction
