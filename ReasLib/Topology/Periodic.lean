/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace Function

/-- A pointwise limit into a Hausdorff space of functions eventually having a fixed
period has the same period, provided the indexing filter is nontrivial. -/
theorem periodic_of_tendsto
    {α β ι : Type*} [Add α] [TopologicalSpace β] [T2Space β]
    {l : Filter ι} [Filter.NeBot l] {u : ι → α → β} {f : α → β} {p : α}
    (hper : ∀ᶠ i in l, Periodic (u i) p)
    (hlim : ∀ x, Filter.Tendsto (fun i => u i x) l (nhds (f x))) :
    Periodic f p := by
  intro x
  have hEventuallyEq : (fun i => u i (x + p)) =ᶠ[l] (fun i => u i x) :=
    hper.mono fun _ hi => hi x
  exact tendsto_nhds_unique_of_eventuallyEq (hlim (x + p)) (hlim x) hEventuallyEq

end Function

end
