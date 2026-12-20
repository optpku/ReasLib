/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Bounded continuous separators

In a completely regular space, every point in an open set admits a bounded
continuous real-valued function that equals one at the point and vanishes
outside the open set. The construction takes the complement of the usual
unit-interval separator, giving a function with values in `[0, 1]`.
-/

public section

open scoped BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {Ω : Type*} [TopologicalSpace Ω]

/-- An open neighborhood admits a bounded continuous real-valued
separator that is `1` at the chosen point and vanishes off the open set. -/
lemma exists_one_zero_off_open [CompletelyRegularSpace Ω]
    {U : Set Ω} (hU : IsOpen U) {x : Ω} (hx : x ∈ U) :
    ∃ f : Ω →ᵇ ℝ, f x = 1 ∧ ∀ y ∉ U, f y = 0 := by
  -- Start from the completely regular separator into the unit interval.
  obtain ⟨g, hg, hgx, hgU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hU hx
  let f0 : Ω → ℝ := fun y ↦ 1 - (g y : ℝ)
  have hf0 : Continuous f0 := by
    -- The flipped separator is still continuous after composing with the coercion `I → ℝ`.
    exact continuous_const.sub (continuous_subtype_val.comp hg)
  have hbound : ∀ y, ‖f0 y‖ ≤ 1 := by
    -- Unit-interval bounds keep the flipped separator uniformly bounded by `1`.
    intro y
    have hy0 : 0 ≤ (g y : ℝ) := (g y).2.1
    have hy1 : (g y : ℝ) ≤ 1 := (g y).2.2
    have hy_nonneg : 0 ≤ f0 y := by
      dsimp [f0]
      linarith
    rw [show ‖f0 y‖ = f0 y by exact abs_of_nonneg hy_nonneg]
    dsimp [f0]
    linarith
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f0 hf0 1 hbound, ?_, ?_⟩
  · -- The flip turns the value `0` at `x` into the value `1`.
    change f0 x = 1
    have hgx' : (g x : ℝ) = 0 := by
      simpa using congrArg (fun t : Set.Icc (0 : ℝ) 1 ↦ (t : ℝ)) hgx
    dsimp [f0]
    linarith
  · -- Off `U`, the original separator is `1`, so the flipped one vanishes.
    intro y hyU
    change f0 y = 0
    have hgy : (g y : ℝ) = 1 := by
      simpa using congrArg (fun t : Set.Icc (0 : ℝ) 1 ↦ (t : ℝ)) (hgU hyU)
    dsimp [f0]
    linarith

end BoundedContinuousFunction
