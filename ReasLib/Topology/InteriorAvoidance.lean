module

public import Mathlib.Data.Set.Disjoint
public import Mathlib.Topology.Basic

public section

open Set

variable {E : Type*}

/-- A set `K ⊆ E` is `S`-free when its interior contains no point of the forbidden set `S`. -/
@[expose] def is_free_of [TopologicalSpace E] (S : Set E) (K : Set E) : Prop :=
  Disjoint (interior K) S

/-- A set is `S`-free exactly when no point of the forbidden set `S` lies in its interior. -/
theorem is_free_of_iff
    [TopologicalSpace E]
    {S K : Set E} :
    is_free_of S K ↔ ∀ x ∈ S, x ∉ interior K := by
  rw [is_free_of, disjoint_left]
  constructor
  · intro h x hxS hxK
    exact h hxK hxS
  · intro h x hxK hxS
    exact h x hxS hxK

/-- If `K` is `S`-free, then every point of `S` lies outside the interior of `K`. -/
theorem is_free_of.not_mem_interior
    [TopologicalSpace E]
    {S K : Set E}
    (hK : is_free_of S K)
    {x : E}
    (hxS : x ∈ S) :
    x ∉ interior K :=
  (is_free_of_iff.mp hK) x hxS
