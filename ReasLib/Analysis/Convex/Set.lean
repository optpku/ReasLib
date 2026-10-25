/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Convex sets in real vector spaces

Characterizations of convexity for subsets of real vector spaces.
-/

universe u

/-- A subset of a real vector space is convex exactly when it contains every combination
`t • x + (1 - t) • y` of its points with `t ∈ [0, 1]`. -/
public theorem convex_iff_smul_add_sub_mem {E : Type u} [AddCommGroup E] [Module ℝ E] (C : Set E) :
    Convex ℝ C ↔
      ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t • x + (1 - t) • y ∈ C := by
  constructor
  · intro h
    exact fun {x} {y} hx hy {t} ht ↦
      (convex_iff_add_mem.1 h) hx hy ht.1 (sub_nonneg.2 ht.2) (by ring)
  · intro h
    refine convex_iff_add_mem.2 ?_
    intro x hx y hy a b ha hb hab
    have ha1 : a ≤ (1 : ℝ) := by linarith
    have hb' : b = 1 - a := by linarith
    simpa [hb'] using h hx hy ⟨ha, ha1⟩

/-- A point of a convex subset of `ℝ` outside its interior is a lower or upper order
endpoint of the set. -/
public theorem endpointOrder_of_mem_convex_not_mem_interior
    {s : Set ℝ} (hs : Convex ℝ s) {x : ℝ} (_hx : x ∈ s) (hx_int : x ∉ interior s) :
    (∀ y ∈ s, x ≤ y) ∨ (∀ y ∈ s, y ≤ x) := by
  by_contra hendpoint
  have hy_exists : ∃ y ∈ s, y < x := by
    by_contra hy_exists
    apply hendpoint
    left
    intro y hy
    by_contra hxy
    exact hy_exists ⟨y, hy, lt_of_not_ge hxy⟩
  have hz_exists : ∃ z ∈ s, x < z := by
    by_contra hz_exists
    apply hendpoint
    right
    intro z hz
    by_contra hxz
    exact hz_exists ⟨z, hz, lt_of_not_ge hxz⟩
  rcases hy_exists with ⟨y, hy, hyx⟩
  rcases hz_exists with ⟨z, hz, hxz⟩
  have hs_ord : Set.OrdConnected s := hs.ordConnected
  have hIoo_subset : Set.Ioo y z ⊆ s := by
    intro w hw
    exact hs_ord.out hy hz ⟨hw.1.le, hw.2.le⟩
  have hxIoo : x ∈ Set.Ioo y z := ⟨hyx, hxz⟩
  -- A point with domain points strictly on both sides lies in an open interval contained in `s`.
  exact hx_int <| mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxIoo) hIoo_subset

