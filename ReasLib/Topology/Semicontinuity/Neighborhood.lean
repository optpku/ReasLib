module

public import Mathlib.Topology.Semicontinuity.Defs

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
