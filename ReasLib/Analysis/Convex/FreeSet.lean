/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import ReasLib.Topology.InteriorAvoidance

/-!
# Maximal convex sets avoiding a prescribed set in their interiors

A set is `S`-free if its interior is disjoint from `S`. The predicate
`is_maximal_free_of S K` says that `K` is maximal under inclusion among
convex `S`-free sets. Its lemmas give convexity, interior avoidance, and
equality with any convex `S`-free superset.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 6.2.2.
-/

public section

open Set

variable {E : Type*}

/-- A maximal `S`-free convex set is a convex `S`-free set that admits no larger convex
`S`-free superset. -/
@[expose] def is_maximal_free_of [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (S : Set E) (K : Set E) : Prop :=
  Convex ℝ K ∧
    is_free_of S K ∧
      ∀ L : Set E, K ⊆ L → Convex ℝ L → is_free_of S L → L = K

/-- `is_maximal_free_of S K` unfolds to convexity, `S`-freeness, and maximality among convex
`S`-free supersets. -/
theorem is_maximal_free_of_iff
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {S K : Set E} :
    is_maximal_free_of S K ↔
      Convex ℝ K ∧
        is_free_of S K ∧
          ∀ L : Set E, K ⊆ L → Convex ℝ L → is_free_of S L → L = K :=
  Iff.rfl

/-- A maximal `S`-free set is convex. -/
theorem is_maximal_free_of.convex
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {S K : Set E}
    (hK : is_maximal_free_of S K) :
    Convex ℝ K :=
  hK.1

/-- A maximal `S`-free set is `S`-free. -/
theorem is_maximal_free_of.free
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {S K : Set E}
    (hK : is_maximal_free_of S K) :
    is_free_of S K :=
  hK.2.1

/-- Maximality among convex `S`-free supersets gives equality with any larger convex `S`-free
superset. -/
theorem is_maximal_free_of.eq_of_subset
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {S K : Set E}
    (hK : is_maximal_free_of S K)
    {L : Set E}
    (hKL : K ⊆ L)
    (hL_convex : Convex ℝ L)
    (hL_free : is_free_of S L) :
    L = K :=
  hK.2.2 L hKL hL_convex hL_free
