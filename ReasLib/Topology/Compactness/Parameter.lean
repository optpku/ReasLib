/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Compactness.Compact

/-!
# Uniform control near a compact slice

A neighborhood condition that holds along a compact slice persists for all
parameters sufficiently near the base point. The relative form allows a
one-sided parameter domain and a map defined only on the compact set.
-/

public section

open Filter Set
open scoped Topology

namespace IsCompact

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K : Set Y} {x₀ : X}

/-- Uniformize a neighborhood condition on a compact slice of a product domain. -/
theorem eventually_forall_mem_of_continuousWithinAt (hK : IsCompact K)
    (f : X → Y → Z) (W : Set Z) {S : Set X} (h : ∀ y ∈ K, W ∈ 𝓝 (f x₀ y))
    (hf : ∀ y ∈ K, ContinuousWithinAt f.uncurry (S ×ˢ K) (x₀, y)) :
    ∀ᶠ x in 𝓝[S] x₀, ∀ y ∈ K, f x y ∈ W := by
  have hu : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, (x, y) ∈ S ×ˢ K → f x y ∈ W := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    exact eventually_nhdsWithin_iff.mp ((hf y hy).eventually (h y hy))
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hS y hy
  exact hx y hy ⟨hS, hy⟩

/-- Continuity is only needed at points of the compact slice. -/
theorem eventually_forall_mem_of_continuousAt (hK : IsCompact K)
    (f : X → Y → Z) (W : Set Z) (h : ∀ y ∈ K, W ∈ 𝓝 (f x₀ y))
    (hf : ∀ y ∈ K, ContinuousAt f.uncurry (x₀, y)) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, f x y ∈ W := by
  rw [← nhdsWithin_univ]
  exact hK.eventually_forall_mem_of_continuousWithinAt f W h
    (fun y hy => (hf y hy).continuousWithinAt)

/-- A jointly continuous family maps a compact set into a fixed neighborhood
for all parameters near the base point. -/
theorem eventually_forall_mem (hK : IsCompact K) (f : X → Y → Z) (W : Set Z)
    (h : ∀ y ∈ K, W ∈ 𝓝 (f x₀ y)) (hf : Continuous f.uncurry := by fun_prop) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, f x y ∈ W :=
  hK.eventually_forall_mem_of_continuousAt f W h fun _ _ => hf.continuousAt

end IsCompact
