/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.Topology.Category.TopCat.Subset

@[expose] public section

open CategoryTheory Opposite Set TopCat TopologicalSpace

noncomputable section

universe u

namespace Topology.NonSpectralCounterexample

/-- The closed subsets prescribed for the disjoint union `Y ⊕ Unit`. -/
def counterexampleClosedFamily {Y : Type u} [TopologicalSpace Y] (y : Y) :
    Set (Set (Y ⊕ Unit)) :=
  ({∅, {Sum.inl y}} : Set (Set (Y ⊕ Unit))) ∪
    {S | ∃ F : Set Y, IsClosed F ∧ S = Sum.inl '' F ∪ {Sum.inr ()}}

/-- The extra point adjoined to `Y` in the counterexample space. -/
def counterexampleExtraPoint {Y : Type u} : Y ⊕ Unit := Sum.inr ()

/-- The point of the counterexample space corresponding to the chosen point `y : Y`. -/
def counterexampleYPoint {Y : Type u} (y : Y) : Y ⊕ Unit := Sum.inl y

/-- The closed subset `Z = {x, y}` in the counterexample space. -/
def counterexampleClosedSubset {Y : Type u} (y : Y) : Set (Y ⊕ Unit) :=
  {counterexampleExtraPoint, counterexampleYPoint y}

/-- A universe-correct representative of a two-element value type. -/
abbrev counterexampleValue : Type u := ULift.{u} Bool

end Topology.NonSpectralCounterexample

end
