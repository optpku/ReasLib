/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Connected sets and order

A nonempty subset of the real line is connected exactly when it is an interval
or a singleton. In a linear order with the order topology, an order-connected
set lies on one side of each of its frontier points. A continuous function
into an ordered space has constant sign on any preconnected set on which it
never takes the value zero.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 7, Section 2.
-/

public section

/-- Two points in an open order-connected set lie inside a bounded
open interval contained in that set. -/
protected lemma IsOpen.Internal.exists_Ioo_cover_pair {S : Set ℝ} (hS : IsOpen S)
    (hOrd : Set.OrdConnected S) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ l r, x ∈ Set.Ioo l r ∧ y ∈ Set.Ioo l r ∧ Set.Ioo l r ⊆ S := by
  -- Choose interior bounds outside the smaller and larger of the two points.
  have hMin : min x y ∈ S := (min_choice x y).elim (·.symm ▸ hx) (·.symm ▸ hy)
  have hMax : max x y ∈ S := (max_choice x y).elim (·.symm ▸ hx) (·.symm ▸ hy)
  obtain ⟨a, _, ha, hsub₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds hMin)
  obtain ⟨_, b, hb, hsub₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds hMax)
  obtain ⟨l, hal, hl⟩ := exists_between ha.1
  obtain ⟨r, hr, hrb⟩ := exists_between hb.2
  refine ⟨l, r, ⟨hl.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hr⟩,
    ⟨hl.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hr⟩, ?_⟩
  exact Set.Ioo_subset_Icc_self.trans
    (hOrd.out (hsub₁ ⟨hal, hl.trans ha.2⟩) (hsub₂ ⟨hb.1.trans hr, hrb⟩))

/-- A nonempty subset of the real line is connected exactly when it is order-connected or a singleton. -/
theorem Real.isConnected_iff_interval_or_singleton {S : Set ℝ} (hS : S.Nonempty) :
    IsConnected S ↔ Set.OrdConnected S ∨ ∃ x : ℝ, S = ({x} : Set ℝ) := by
  constructor
  · intro h
    have hpre : IsPreconnected S := h.isPreconnected
    have hOC : Set.OrdConnected S := (isPreconnected_iff_ordConnected).1 hpre
    exact Or.inl hOC
  · intro h
    rcases h with hOC | ⟨x, rfl⟩
    · have hpre : IsPreconnected S := (isPreconnected_iff_ordConnected).2 hOC
      exact ⟨hS, hpre⟩
    · simpa using (isConnected_singleton (x := x))

/-- An order-connected set in a linear order with its order topology lies entirely on one
side of each of its frontier points. -/
theorem Set.OrdConnected.subset_Ici_or_subset_Iic_of_mem_frontier
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {s : Set α} (hs : Set.OrdConnected s) {m : α} (hm : m ∈ frontier s) :
    s ⊆ Set.Ici m ∨ s ⊆ Set.Iic m := by
  classical
  by_cases hright : s ⊆ Set.Ici m
  · exact Or.inl hright
  · right
    intro x hx
    by_contra hxm
    have hmx : m < x := not_le.mp hxm
    rcases Set.not_subset.mp hright with ⟨y, hy, hym⟩
    have hym' : y < m := not_le.mp hym
    apply hm.2
    refine mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hym', hmx⟩) ?_)
    intro z hz
    exact hs.out hy hx ⟨hz.1.le, hz.2.le⟩

/-- A continuous function into a linearly ordered space with the order topology
has constant sign on any preconnected set where it does not vanish. -/
theorem IsPreconnected.sign_eq_of_continuousOn
    {α β : Type*} [TopologicalSpace α] [LinearOrder β] [Zero β]
    [TopologicalSpace β] [OrderTopology β] {s : Set α} (hs : IsPreconnected s)
    {f : α → β} (hf : ContinuousOn f s) (hzero : ∀ x ∈ s, f x ≠ 0)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : SignType.sign (f x) = SignType.sign (f y) := by
  have hsign : ContinuousOn (fun z ↦ SignType.sign (f z)) s := by
    intro z hz
    exact (continuousAt_sign_of_ne_zero (hzero z hz)).comp_continuousWithinAt (hf z hz)
  exact hs.constant hsign hx hy
