/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.NhdsWithin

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

/-- A function is lower semicontinuous at x if it has a lower semicontinuous minorant
that agrees with it at x. -/
lemma lowerSemicontinuousAt_of_le_of_eq {α β : Type*} [TopologicalSpace α] [Preorder β]
    {f g : α → β} {x : α} (hg : LowerSemicontinuousAt g x) (hle : g ≤ f)
    (hxeq : g x = f x) : LowerSemicontinuousAt f x := by
  rw [lowerSemicontinuousAt_iff] at hg ⊢
  intro y hy
  have hy' : y < g x := by
    simpa [hxeq] using hy
  have h := hg y hy'
  refine h.mono ?_
  intro x' hx'
  exact lt_of_lt_of_le hx' (hle x')

/-- Upper semicontinuity at a point within each of two sets implies upper
semicontinuity at that point within their union. -/
lemma upperSemicontinuousWithinAt_union {α : Type*} [TopologicalSpace α] {β : Type*} [Preorder β]
    {f : α → β} {s t : Set α} {x : α} :
    UpperSemicontinuousWithinAt f s x → UpperSemicontinuousWithinAt f t x →
      UpperSemicontinuousWithinAt f (s ∪ t) x := by
  intro hs ht y hxy
  have hs' : ∀ᶠ x' in nhdsWithin x s, f x' < y := hs y hxy
  have ht' : ∀ᶠ x' in nhdsWithin x t, f x' < y := ht y hxy
  have : ∀ᶠ x' in nhdsWithin x s ⊔ nhdsWithin x t, f x' < y :=
    (Filter.eventually_sup.2 ⟨hs', ht'⟩)
  simpa [UpperSemicontinuousWithinAt, nhdsWithin_union] using this

/-- Upper semicontinuity at a point within every member of a finite family
implies upper semicontinuity there within their union. -/
lemma upperSemicontinuousWithinAt_sUnion_of_finite {α : Type*} [TopologicalSpace α] {β : Type*}
    [Preorder β] {f : α → β} {x : α} {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Finite)
    (husc : ∀ s ∈ 𝒮, UpperSemicontinuousWithinAt f s x) :
    UpperSemicontinuousWithinAt f (⋃₀ 𝒮) x := by
  intro y hxy
  have h' : ∀ s, ∀ hs : s ∈ 𝒮, ∀ᶠ x' in nhdsWithin x s, f x' < y :=
    fun s hs => husc s hs y hxy
  have : ∀ᶠ x' in ⨆ s ∈ 𝒮, nhdsWithin x s, f x' < y :=
    (Filter.eventually_iSup.2 fun s => (Filter.eventually_iSup.2 fun hs => h' s hs))
  simpa [UpperSemicontinuousWithinAt, nhdsWithin_sUnion h𝒮 x] using this

/-- Sets that agree on a neighborhood of `x` give equivalent upper semicontinuity
conditions at `x` within those sets. -/
lemma upperSemicontinuousWithinAt_congr_of_local_eq {α : Type*} [TopologicalSpace α] {β : Type*}
    [Preorder β] {f : α → β} {s t U : Set α} {x : α} (hU : U ∈ nhds x)
    (hEq : U ∩ s = U ∩ t) :
    UpperSemicontinuousWithinAt f s x ↔ UpperSemicontinuousWithinAt f t x := by
  have hEvent : s =ᶠ[nhds x] t := by
    refine Filter.mem_of_superset hU ?_
    intro y hyU
    have : (y ∈ s ↔ y ∈ t) := by
      constructor
      · intro hys
        have : y ∈ U ∩ s := ⟨hyU, hys⟩
        have : y ∈ U ∩ t := by simpa [hEq] using this
        exact this.2
      · intro hyt
        have : y ∈ U ∩ t := ⟨hyU, hyt⟩
        have : y ∈ U ∩ s := by simpa [hEq] using this
        exact this.2
    exact propext this
  have hnhds : nhdsWithin x s = nhdsWithin x t :=
    (nhdsWithin_eq_iff_eventuallyEqSet (s := s) (t := t) (x := x)).2 hEvent
  constructor
  · intro hs y hxy
    simpa [UpperSemicontinuousWithinAt, hnhds] using hs y hxy
  · intro ht y hxy
    simpa [UpperSemicontinuousWithinAt, hnhds] using ht y hxy
