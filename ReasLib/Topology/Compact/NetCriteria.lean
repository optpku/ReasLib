/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Tactic

/-!
# Compactness criteria using nets

A subset is compact exactly when every family of closed sets whose finite
intersections meet the subset has a total intersection that meets it. In a
Hausdorff space, compactness is also equivalent to every net in the subset
having a cluster point there, or, equivalently, a subnet converging there.

The subnet construction orders pairs of a neighborhood of a cluster point
and an index whose net value lies in that neighborhood. Projection to the
original indices gives a monotone, cofinal reindexing.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Chapter 1.
-/

open Filter
open scoped Topology

universe u v

@[expose] public section

variable {X : Type u} [TopologicalSpace X]

/-- The closed-set finite-intersection property relative to a subset `C` of a topological space. -/
def ClosedSetFiniteIntersectionPropertyIn (C : Set X) : Prop :=
  ∀ ⦃J : Type u⦄ (Z : J → Set X),
    (∀ j, IsClosed (Z j)) →
      (∀ I : Finset J, (C ∩ ⋂ i ∈ I, Z i).Nonempty) →
        (C ∩ ⋂ j, Z j).Nonempty

/-- Every net with values in `C` has a cluster point in `C`.
The index universe includes the universe of `X` so it can index finite families of closed sets. -/
def EveryNetHasClusterPointIn (C : Set X) : Prop :=
  ∀ ⦃A : Type (max u v)⦄ [Nonempty A] [Preorder A] [IsDirectedOrder A] (u : A → X),
    (∀ a, u a ∈ C) → ∃ x ∈ C, MapClusterPt x atTop u

/-- Every net with values in `C` has a subnet converging to a point of `C`.
The common index universe can accommodate pairs of neighborhoods and original indices. -/
def EveryNetHasConvergentSubnetIn (C : Set X) : Prop :=
  ∀ ⦃A : Type (max u v)⦄ [Nonempty A] [Preorder A] [IsDirectedOrder A] (u : A → X),
    (∀ a, u a ∈ C) →
      ∃ x ∈ C, ∃ (B : Type (max u v)) (_ : Nonempty B) (_ : Preorder B) (_ : IsDirectedOrder B)
        (φ : B → A),
        Monotone φ ∧ Tendsto φ atTop atTop ∧ Tendsto (u ∘ φ) atTop (𝓝 x)

/-- A subset is compact iff every family of closed sets with the finite-intersection property meets it. -/
theorem isCompact_iff_closedSetFiniteIntersectionPropertyIn (C : Set X) :
    IsCompact C ↔ ClosedSetFiniteIntersectionPropertyIn C := by
  constructor
  · intro hC J Z hZ hfinite
    by_contra hCZ
    rcases (isCompact_iff_finite_subfamily_closed.mp hC) Z hZ
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hCZ)) with ⟨I, hI⟩
    exact (Set.not_nonempty_iff_eq_empty.mpr hI.inter_eq) (hfinite I)
  · intro hC
    refine (isCompact_iff_finite_subfamily_closed.mpr ?_)
    intro J Z hZ hCZ
    by_contra hfinite
    have hfinite' : ∀ I : Finset J, (C ∩ ⋂ i ∈ I, Z i).Nonempty := by
      intro I
      by_contra hI
      exact hfinite ⟨I, Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hI)⟩
    exact (Set.not_nonempty_iff_eq_empty.mpr hCZ.inter_eq) (hC Z hZ hfinite')

/-- The cluster-point criterion and the convergent-subnet criterion are equivalent. -/
theorem everyNetHasClusterPointIn_iff_everyNetHasConvergentSubnetIn (C : Set X) :
    EveryNetHasClusterPointIn.{u, v} C ↔ EveryNetHasConvergentSubnetIn.{u, v} C := by
  constructor
  · intro h A _ _ _ net hnet
    obtain ⟨x, hx, hcluster⟩ := h net hnet
    have hit (s : Set X) (hs : s ∈ 𝓝 x) (a : A) :
        ∃ b, a ≤ b ∧ net b ∈ s :=
      frequently_atTop.mp (mapClusterPt_iff_frequently.mp hcluster s hs) a
    let B := {p : (Set X)ᵒᵈ × A //
      OrderDual.ofDual p.1 ∈ 𝓝 x ∧ net p.2 ∈ OrderDual.ofDual p.1}
    haveI : Nonempty B := ⟨⟨(Set.univ, Classical.choice ‹Nonempty A›), univ_mem, Set.mem_univ _⟩⟩
    haveI : IsDirectedOrder B := ⟨fun p q ↦ by
      obtain ⟨a, hpa, hqa⟩ := exists_ge_ge p.val.2 q.val.2
      have hs := inter_mem p.property.1 q.property.1
      obtain ⟨b, hab, hb⟩ := hit ((p.val.1 : Set X) ∩ (q.val.1 : Set X)) hs a
      exact ⟨⟨(OrderDual.toDual ((p.val.1 : Set X) ∩ (q.val.1 : Set X)), b), hs, hb⟩,
        ⟨Set.inter_subset_left, hpa.trans hab⟩, ⟨Set.inter_subset_right, hqa.trans hab⟩⟩⟩
    let φ : B → A := fun p ↦ p.val.2
    have hmono : Monotone φ := fun _ _ hpq ↦ hpq.2
    refine ⟨x, hx, B, inferInstance, inferInstance, inferInstance, φ, hmono, ?_, ?_⟩
    · exact (tendsto_atTop_atTop_iff_of_monotone hmono).mpr
        fun a ↦ ⟨⟨(Set.univ, a), univ_mem, Set.mem_univ _⟩, le_rfl⟩
    · apply tendsto_atTop'.mpr
      intro s hs
      obtain ⟨b, _, hb⟩ := hit s hs (Classical.choice ‹Nonempty A›)
      exact ⟨⟨(s, b), hs, hb⟩, fun p hp ↦ hp.1 p.property.2⟩
  · intro h A _ _ _ net hnet
    obtain ⟨x, hx, B, _, _, _, φ, _, hφ, hconv⟩ := h net hnet
    exact ⟨x, hx, hconv.mapClusterPt.of_comp hφ⟩

/-- Every net in `C` has a cluster point in `C` iff `C` is compact. -/
theorem isCompact_iff_everyNetHasClusterPointIn [T2Space X] (C : Set X) :
    IsCompact C ↔ EveryNetHasClusterPointIn.{u, v} C := by
  constructor
  · intro h A _ _ _ net hnet
    exact h.exists_mapClusterPt (le_principal_iff.mpr
      (Filter.eventually_map.mpr (Filter.Eventually.of_forall hnet)))
  · intro h
    apply (isCompact_iff_closedSetFiniteIntersectionPropertyIn C).mpr
    intro J Z hZ hfinite
    classical
    choose net hnet using hfinite
    let A := ULift.{v} (Finset J)
    let lifted : A → X := net ∘ ULift.down
    obtain ⟨x, hx, hcluster⟩ := h lifted (fun a ↦ (hnet a.down).1)
    refine ⟨x, hx, Set.mem_iInter.mpr fun j ↦ (hZ j).mem_of_mapClusterPt hcluster ?_⟩
    exact eventually_atTop.mpr ⟨⟨{j}⟩, fun a ha ↦
      Set.mem_iInter.mp (Set.mem_iInter.mp (hnet a.down).2 j) (ha (Finset.mem_singleton_self j))⟩

/-- Every net in `C` has a convergent subnet with limit in `C` iff `C` is compact. -/
theorem isCompact_iff_everyNetHasConvergentSubnetIn [T2Space X] (C : Set X) :
    IsCompact C ↔ EveryNetHasConvergentSubnetIn.{u, v} C :=
  (isCompact_iff_everyNetHasClusterPointIn.{u, v} C).trans
    (everyNetHasClusterPointIn_iff_everyNetHasConvergentSubnetIn.{u, v} C)

/-- For a subset `C` of a Hausdorff topological space, compactness and the three net criteria are equivalent. -/
theorem isCompact_tfae [T2Space X] (C : Set X) :
    List.TFAE [
      IsCompact C,
      ClosedSetFiniteIntersectionPropertyIn C,
      EveryNetHasClusterPointIn.{u, v} C,
      EveryNetHasConvergentSubnetIn.{u, v} C
    ] := by
  tfae_have 1 ↔ 2 := isCompact_iff_closedSetFiniteIntersectionPropertyIn C
  tfae_have 1 ↔ 3 := isCompact_iff_everyNetHasClusterPointIn C
  tfae_have 3 ↔ 4 := everyNetHasClusterPointIn_iff_everyNetHasConvergentSubnetIn C
  tfae_finish
