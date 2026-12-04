/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Neighborhood criteria for semicontinuity

A function into a preorder is lower semicontinuous at a point exactly when
strict lower bounds on its value persist throughout some neighborhood.
In particular, a lower semicontinuous minorant that agrees there suffices.
Upper semicontinuity within a set depends only on its intersection with a
neighborhood of the point and passes from each member of a finite family
to their union.
-/

public section

open scoped Topology

universe u v

/-- A function into a preorder is lower semicontinuous at `x` if and only if each strict lower
bound of `f x` remains a strict lower bound of `f` throughout some neighborhood of `x`. -/
theorem lowerSemicontinuousAt_iff_exists_mem_nhds
    {X : Type u} {Y : Type v} [TopologicalSpace X] [Preorder Y] {f : X → Y} {x : X} :
    LowerSemicontinuousAt f x ↔
      ∀ ξ, ξ < f x → ∃ V : Set X, V ∈ 𝓝 x ∧ ∀ y ∈ V, ξ < f y := by
  simp only [lowerSemicontinuousAt_iff, Filter.eventually_iff_exists_mem]
