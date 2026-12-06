/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Basic
public import ReasLib.Analysis.Convex.Set

/-!
# Closed convex sets

A subset of a real module equipped with a topology is closed convex if it is
topologically closed and convex over `ℝ`. The defining equivalence and its
projections express these two conditions.
-/

universe u

/- vogel | Chap02.Assumption_A1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Assumption_A1.ClosedConvex -/
#check (@_root_.Set.ClosedConvex.{u} :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] (C : Set E), Prop)

#check (@_root_.Set.closedConvex_iff.{u} :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] {C : Set E},
    Set.ClosedConvex C ↔ IsClosed C ∧ Convex ℝ C)

#check (@_root_.Set.ClosedConvex.isClosed.{u} :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] {C : Set E},
    Set.ClosedConvex C → IsClosed C)

#check (@_root_.Set.ClosedConvex.convex.{u} :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] {C : Set E},
    Set.ClosedConvex C → Convex ℝ C)
