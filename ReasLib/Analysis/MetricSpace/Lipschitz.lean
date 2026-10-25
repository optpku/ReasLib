/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- A Lipschitz constant for the real-valued restriction of an extended-real-valued function
on a set bounds its absolute increment between any two points of that set. -/
public lemma abs_toReal_sub_le_mul_dist_of_lipschitzOnWith
    (f : E → EReal) {s : Set E} {L : NNReal}
    (hLip : LipschitzOnWith L (fun z ↦ (f z).toReal) s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) :
    |(f y).toReal - (f x).toReal| ≤ (L : ℝ) * dist y x := by
  -- This is the metric reformulation of `LipschitzOnWith` for a real-valued codomain.
  simpa [Real.dist_eq] using hLip.dist_le_mul y hy x hx
