/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.ClusterPt
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Continuous
import Mathlib.Topology.ClusterPt

/-!
# Convergence and cluster points of nets

A net converges to a point when it is eventually in every neighborhood of that point.
A cluster point has a net value in every neighborhood on every tail, or equivalently
is the limit of a subnet obtained by monotone, cofinal reindexing.

Every neighborhood filter is the pushforward of a net's tail filter. The module also
characterizes continuity at a point by preservation of net limits and membership in
the closure of a set by the existence of a convergent net with values in that set.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2017), Chapter 1.
-/

namespace Filter

universe u v

/-- A point `x` is a cluster point of a net `ξ` indexed by a nonempty directed preorder
if and only if each neighborhood of `x` contains a value of `ξ` on every inclusive tail. -/
public theorem mapClusterPt_atTop_iff {A : Type u} [Nonempty A] [Preorder A] [IsDirectedOrder A]
    {X : Type v} [TopologicalSpace X] (ξ : A → X) (x : X) :
    MapClusterPt x Filter.atTop ξ ↔
      ∀ V : Set X, V ∈ nhds x → ∀ b : A, ∃ a : A, b ≤ a ∧ ξ a ∈ V := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h V hV b
    exact (Filter.frequently_atTop.mp (h V hV)) b
  · intro h V hV
    exact Filter.frequently_atTop.mpr (h V hV)

variable {A : Type u} [Preorder A] [IsDirectedOrder A] [Nonempty A]
variable {X : Type v} [TopologicalSpace X]

/-- A net indexed by a nonempty directed preorder converges to `x` if and only if each
neighborhood of `x` contains every value of the net on some inclusive tail. -/
public theorem tendsto_atTop_nhds_iff (ξ : A → X) (x : X) :
    Tendsto ξ atTop (nhds x) ↔
      ∀ V ∈ nhds x, ∃ b, ∀ a ≥ b, ξ a ∈ V := by
  rw [tendsto_iff_forall_eventually_mem]
  constructor
  · intro h V hV
    exact eventually_atTop.mp (h V hV)
  · intro h V hV
    exact eventually_atTop.mpr (h V hV)

end Filter

section

universe u v

open Filter

private abbrev ClusterHitPair {X : Type u} [TopologicalSpace X] {A : Type v}
    (u : A → X) (x : X) :=
  {p : A × Set X // p.2 ∈ nhds x ∧ u p.1 ∈ p.2}

/-- Package an index whose net value lies in the given neighborhood of `x`. -/
private def ClusterHitPair.ofHit {X : Type u} [TopologicalSpace X] {A : Type v}
    {u : A → X} {x : X} (a : A) (V : Set X) (hV : V ∈ nhds x) (ha : u a ∈ V) :
    ClusterHitPair u x :=
  ⟨(a, V), hV, ha⟩

private abbrev ClusterHitPair.index {X : Type u} [TopologicalSpace X] {A : Type v}
    {u : A → X} {x : X} (p : ClusterHitPair u x) : A :=
  p.val.1

private abbrev ClusterHitPair.neighborhood {X : Type u} [TopologicalSpace X] {A : Type v}
    {u : A → X} {x : X} (p : ClusterHitPair u x) : Set X :=
  p.val.2

private lemma ClusterHitPair.neighborhood_mem {X : Type u} [TopologicalSpace X] {A : Type v}
    {u : A → X} {x : X} (p : ClusterHitPair u x) : p.neighborhood ∈ nhds x :=
  p.property.1

private lemma ClusterHitPair.hit_mem {X : Type u} [TopologicalSpace X] {A : Type v}
    {u : A → X} {x : X} (p : ClusterHitPair u x) : u p.index ∈ p.neighborhood :=
  p.property.2

@[implicit_reducible]
private def clusterHitPairPreorder {X : Type u} [TopologicalSpace X] {A : Type v}
    [Preorder A] {u : A → X} {x : X} : Preorder (ClusterHitPair u x) where
  le p q := p.index ≤ q.index ∧ q.neighborhood ⊆ p.neighborhood
  lt p q := (p.index ≤ q.index ∧ q.neighborhood ⊆ p.neighborhood) ∧
    ¬ (q.index ≤ p.index ∧ p.neighborhood ⊆ q.neighborhood)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl p := ⟨le_rfl, Set.Subset.rfl⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, Set.Subset.trans hqr.2 hpq.2⟩

private lemma clusterHitPair_nonempty {X : Type u} [TopologicalSpace X] {A : Type v}
    [Nonempty A] [Preorder A] {u : A → X} {x : X}
    (hcluster : ∀ V : Set X, V ∈ nhds x → ∀ a₀ : A, ∃ a : A, a₀ ≤ a ∧ u a ∈ V) :
    Nonempty (ClusterHitPair u x) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨a, _, ha_mem⟩ := hcluster Set.univ Filter.univ_mem a₀
  exact ⟨ClusterHitPair.ofHit (u := u) (x := x) a Set.univ Filter.univ_mem ha_mem⟩

private lemma clusterHitPair_directed {X : Type u} [TopologicalSpace X] {A : Type v}
    [Preorder A] [IsDirectedOrder A] {u : A → X} {x : X}
    (hcluster : ∀ V : Set X, V ∈ nhds x → ∀ a₀ : A, ∃ a : A, a₀ ≤ a ∧ u a ∈ V) :
    @IsDirectedOrder (ClusterHitPair u x) (clusterHitPairPreorder (u := u) (x := x)).toLE := by
  refine ⟨?_⟩
  intro p q
  obtain ⟨a₀, hpa₀, hqa₀⟩ := exists_ge_ge p.index q.index
  have hpq_mem : p.neighborhood ∩ q.neighborhood ∈ nhds x :=
    Filter.inter_mem p.neighborhood_mem q.neighborhood_mem
  obtain ⟨a, ha₀a, ha_mem⟩ := hcluster (p.neighborhood ∩ q.neighborhood) hpq_mem a₀
  refine ⟨ClusterHitPair.ofHit (u := u) (x := x) a
    (p.neighborhood ∩ q.neighborhood) hpq_mem ha_mem, ?_, ?_⟩
  · exact ⟨hpa₀.trans ha₀a, Set.inter_subset_left⟩
  · exact ⟨hqa₀.trans ha₀a, Set.inter_subset_right⟩

private lemma clusterHitPair_index_monotone {X : Type u} [TopologicalSpace X] {A : Type v}
    [Preorder A] {u : A → X} {x : X} :
    @Monotone (ClusterHitPair u x) A (clusterHitPairPreorder (u := u) (x := x))
      inferInstance ClusterHitPair.index := by
  intro p q hpq
  exact hpq.1

private lemma clusterHitPair_index_tendsto_atTop {X : Type u} [TopologicalSpace X]
    {A : Type v} [Nonempty A] [Preorder A] [IsDirectedOrder A] {u : A → X} {x : X}
    (hcluster : ∀ V : Set X, V ∈ nhds x → ∀ a₀ : A, ∃ a : A, a₀ ≤ a ∧ u a ∈ V) :
    Tendsto (ClusterHitPair.index : ClusterHitPair u x → A)
      (@atTop (ClusterHitPair u x) (clusterHitPairPreorder (u := u) (x := x))) atTop := by
  refine @Monotone.tendsto_atTop_atTop (ClusterHitPair u x) A
    (clusterHitPairPreorder (u := u) (x := x)) inferInstance ClusterHitPair.index
    (clusterHitPair_index_monotone (u := u) (x := x)) ?_
  intro a₀
  obtain ⟨a, ha₀a, ha_mem⟩ := hcluster Set.univ Filter.univ_mem a₀
  exact ⟨ClusterHitPair.ofHit (u := u) (x := x) a Set.univ Filter.univ_mem ha_mem, ha₀a⟩

private lemma clusterHitPair_tendsto_nhds {X : Type u} [TopologicalSpace X] {A : Type v}
    [Nonempty A] [Preorder A] [IsDirectedOrder A] {u : A → X} {x : X}
    (hcluster : ∀ V : Set X, V ∈ nhds x → ∀ a₀ : A, ∃ a : A, a₀ ≤ a ∧ u a ∈ V) :
    Tendsto (u ∘ (ClusterHitPair.index : ClusterHitPair u x → A))
      (@atTop (ClusterHitPair u x) (clusterHitPairPreorder (u := u) (x := x))) (nhds x) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  apply (@Filter.tendsto_atTop_nhds_iff (ClusterHitPair u x) (clusterHitPairPreorder (u := u) (x := x))
    (clusterHitPair_directed (u := u) (x := x) hcluster)
    (clusterHitPair_nonempty (u := u) (x := x) hcluster)
    X inferInstance _ x).2
  intro V hV
  obtain ⟨a, _, ha_mem⟩ := hcluster V hV a₀
  refine ⟨ClusterHitPair.ofHit (u := u) (x := x) a V hV ha_mem, ?_⟩
  intro b hb
  exact hb.2 b.hit_mem

/-- A point `x` is a cluster point of a net indexed by a nonempty directed preorder if and
only if a subnet given by a monotone cofinal reindexing converges to `x`. -/
public theorem mapClusterPt_atTop_iff_exists_subnet_tendsto {X : Type u} [TopologicalSpace X]
    {A : Type v} [Nonempty A] [Preorder A] [IsDirectedOrder A] {u : A → X} {x : X} :
    MapClusterPt x atTop u ↔
      ∃ (B : Type (max u v)) (_ : Nonempty B) (_ : Preorder B) (_ : IsDirectedOrder B)
        (φ : B → A),
        Monotone φ ∧ Tendsto φ atTop atTop ∧ Tendsto (u ∘ φ) atTop (nhds x) := by
  constructor
  · intro hx
    have hx' : ∀ V : Set X, V ∈ nhds x → ∀ a₀ : A, ∃ a : A, a₀ ≤ a ∧ u a ∈ V := by
      rw [mapClusterPt_iff_frequently] at hx
      intro V hV a₀
      have hfreq : ∃ᶠ a in atTop, u a ∈ V := hx V hV
      rw [frequently_atTop] at hfreq
      exact hfreq a₀
    refine ⟨ClusterHitPair u x, clusterHitPair_nonempty (u := u) (x := x) hx',
      clusterHitPairPreorder (u := u) (x := x), clusterHitPair_directed (u := u) (x := x) hx',
      ClusterHitPair.index, ?_⟩
    exact ⟨clusterHitPair_index_monotone (u := u) (x := x),
      clusterHitPair_index_tendsto_atTop (u := u) (x := x) hx',
      clusterHitPair_tendsto_nhds (u := u) (x := x) hx'⟩
  · rintro ⟨B, hNonempty, hPreorder, hDirected, φ, _, hφ, hconv⟩
    have hNeBot : NeBot (@atTop B hPreorder) :=
      atTop_neBot_iff.mpr ⟨hNonempty, hDirected⟩
    exact MapClusterPt.of_comp hφ (@Filter.Tendsto.mapClusterPt X _ B _ _ _ hNeBot hconv)

end

section

universe u v w

open Filter

private abbrev NhdsPoint {X : Type u} [TopologicalSpace X] (x : X) :=
  {p : X × Set X // p.1 ∈ p.2 ∧ p.2 ∈ nhds x}

private abbrev NhdsPoint.value {X : Type u} [TopologicalSpace X] {x : X}
    (p : NhdsPoint x) : X :=
  p.val.1

private abbrev NhdsPoint.carrier {X : Type u} [TopologicalSpace X] {x : X}
    (p : NhdsPoint x) : Set X :=
  p.val.2

private lemma NhdsPoint.value_mem {X : Type u} [TopologicalSpace X] {x : X}
    (p : NhdsPoint x) : p.value ∈ p.carrier :=
  p.property.1

private lemma NhdsPoint.carrier_mem_nhds {X : Type u} [TopologicalSpace X] {x : X}
    (p : NhdsPoint x) : p.carrier ∈ nhds x :=
  p.property.2

private lemma NhdsPoint.nonempty {X : Type u} [TopologicalSpace X] (x : X) :
    Nonempty (NhdsPoint x) :=
  ⟨⟨(x, Set.univ), Set.mem_univ x, Filter.univ_mem⟩⟩

@[implicit_reducible]
private def NhdsPoint.le {X : Type u} [TopologicalSpace X] {x : X} :
    LE (NhdsPoint x) :=
  ⟨fun p q ↦ q.carrier ⊆ p.carrier⟩

@[implicit_reducible]
private def NhdsPoint.preorder {X : Type u} [TopologicalSpace X] {x : X} :
    Preorder (NhdsPoint x) where
  toLE := NhdsPoint.le
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hpq hqr := Set.Subset.trans hqr hpq

private lemma NhdsPoint.directed {X : Type u} [TopologicalSpace X] {x : X} :
    @IsDirectedOrder (NhdsPoint x) (NhdsPoint.preorder (x := x)).toLE := by
  refine ⟨fun p q ↦ ?_⟩
  have hMemNhds : p.carrier ∩ q.carrier ∈ nhds x :=
    Filter.inter_mem p.carrier_mem_nhds q.carrier_mem_nhds
  exact ⟨⟨(x, p.carrier ∩ q.carrier), mem_of_mem_nhds hMemNhds, hMemNhds⟩,
    Set.inter_subset_left, Set.inter_subset_right⟩

private lemma NhdsPoint.directed_ulift {X : Type u} [TopologicalSpace X] {x : X} :
    @IsDirectedOrder (ULift.{v} (NhdsPoint x))
      (@Preorder.lift _ _ NhdsPoint.preorder ULift.down).toLE := by
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨r, hpr, hqr⟩ := (NhdsPoint.directed (x := x)).directed p.down q.down
  exact ⟨ULift.up r, hpr, hqr⟩

private lemma tendsto_liftedNhdsPoint {X : Type u} [TopologicalSpace X] {x : X} :
    Tendsto (fun p : ULift.{v} (NhdsPoint x) ↦ p.down.value)
      (@atTop _ (@Preorder.lift _ _ NhdsPoint.preorder ULift.down)) (nhds x) := by
  apply (@Filter.tendsto_atTop_nhds_iff _
    (@Preorder.lift (ULift.{v} (NhdsPoint x)) _ NhdsPoint.preorder ULift.down) NhdsPoint.directed_ulift ((NhdsPoint.nonempty x).map ULift.up) X _ _ x).2
  intro U hU
  exact ⟨ULift.up ⟨(x, U), mem_of_mem_nhds hU, hU⟩, fun p hp ↦ hp p.down.value_mem⟩

/-- Every neighborhood filter is the pushforward of the tail filter of a net indexed by a
nonempty directed preorder. -/
public theorem Filter.exists_net_map_atTop_eq_nhds {X : Type u} [TopologicalSpace X] (x : X) :
    ∃ (A : Type (max u v)) (_ : Preorder A) (_ : IsDirectedOrder A) (_ : Nonempty A)
      (ξ : A → X), Filter.map ξ atTop = nhds x := by
  let A := ULift.{v} (NhdsPoint x)
  let order : Preorder A := @Preorder.lift _ _ NhdsPoint.preorder ULift.down
  have directed : @IsDirectedOrder A order.toLE := NhdsPoint.directed_ulift
  have nonempty : Nonempty A := (NhdsPoint.nonempty x).map ULift.up
  let ξ : A → X := fun p ↦ p.down.value
  refine ⟨A, order, directed, nonempty, ξ, le_antisymm tendsto_liftedNhdsPoint ?_⟩
  intro s hs
  obtain ⟨p, hp⟩ := (@Filter.mem_atTop_sets A order directed nonempty _).mp (Filter.mem_map.mp hs)
  refine Filter.mem_of_superset p.down.carrier_mem_nhds ?_
  intro y hy
  exact hp (ULift.up ⟨(y, p.down.carrier), hy, p.down.carrier_mem_nhds⟩) Set.Subset.rfl

private lemma continuousAt_of_tendsto_liftedNhdsPoint
    {X : Type u} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {f : X → Y} {x : X}
    (h : Tendsto (fun p : ULift.{v} (NhdsPoint x) ↦ f p.down.value)
      (@atTop _ (@Preorder.lift _ _ NhdsPoint.preorder ULift.down)) (nhds (f x))) :
    ContinuousAt f x := by
  rw [Filter.tendsto_def] at h
  rw [ContinuousAt, Filter.tendsto_def]
  intro V hV
  obtain ⟨p, hp⟩ := (@Filter.mem_atTop_sets _
    (@Preorder.lift (ULift.{v} (NhdsPoint x)) _ NhdsPoint.preorder ULift.down) NhdsPoint.directed_ulift
    ((NhdsPoint.nonempty x).map ULift.up) _).mp (h V hV)
  refine Filter.mem_of_superset p.down.carrier_mem_nhds ?_
  intro y hy
  exact hp (ULift.up ⟨(y, p.down.carrier), hy, p.down.carrier_mem_nhds⟩) Set.Subset.rfl

/-- A function between topological spaces is continuous at `x` if and only if the image of
every net converging to `x` converges to `f x`. -/
public theorem continuousAt_iff_net_tendsto
    {X : Type u} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {f : X → Y} {x : X} :
    ContinuousAt f x ↔
      ∀ {A : Type (max u v)} [Preorder A] [IsDirectedOrder A] (ξ : A → X),
        Tendsto ξ atTop (nhds x) → Tendsto (f ∘ ξ) atTop (nhds (f x)) := by
  constructor
  · intro h A _ _ ξ hξ
    exact h.tendsto.comp hξ
  · intro h
    have hImage := @h (ULift.{v} (NhdsPoint x))
      (@Preorder.lift _ _ NhdsPoint.preorder ULift.down) NhdsPoint.directed_ulift
      (fun p ↦ p.down.value) tendsto_liftedNhdsPoint
    exact continuousAt_of_tendsto_liftedNhdsPoint hImage

end

section

universe u

open Filter

private lemma nhds_reverse_inclusion_directed {X : Type u} [TopologicalSpace X] {x : X} :
    IsDirected {U : Set X // U ∈ nhds x} (fun U V => (V : Set X) ⊆ U) := by
  refine ⟨?_⟩
  intro U V
  -- Intersections provide a common smaller neighborhood, which is an upper bound
  -- for the reverse-inclusion order.
  refine ⟨⟨(U : Set X) ∩ V, inter_mem U.2 V.2⟩, ?_, ?_⟩
  · intro y hy
    exact hy.1
  · intro y hy
    exact hy.2

private theorem exists_tendsto_subtype_of_mem_closure {X : Type u} [TopologicalSpace X]
    {C : Set X} {x : X} (h : x ∈ closure C) :
    ∃ (A : Type u) (_ : Preorder A) (_ : IsDirectedOrder A) (_ : Nonempty A)
      (ξ : A → C), Tendsto (fun a ↦ (ξ a : X)) atTop (nhds x) := by
  classical
  let A := OrderDual {U : Set X // U ∈ nhds x}
  have hDirected : IsDirectedOrder A := nhds_reverse_inclusion_directed
  have hNonempty : Nonempty A := ⟨⟨Set.univ, univ_mem⟩⟩
  have hclosure : ∀ t ∈ nhds x, ∃ y : C, (y : X) ∈ t := (mem_closure_iff_nhds').1 h
  let ξ : A → C := fun U ↦ Classical.choose (hclosure U.val U.2)
  refine ⟨A, inferInstance, hDirected, hNonempty, ξ, ?_⟩
  rw [Filter.tendsto_def]
  intro W hW
  apply (@Filter.mem_atTop_sets A inferInstance hDirected hNonempty _).2
  -- Once the index neighborhood lies inside `W`, the chosen point is also in `W`.
  refine ⟨⟨W, hW⟩, ?_⟩
  intro U hU
  have hξU : (ξ U : X) ∈ U.val := Classical.choose_spec (hclosure U.val U.2)
  exact hU hξU

/-- A point belongs to the closure of a subset `C` of a topological space if and only if
some net with values in `C`, indexed by a nonempty directed preorder in the same universe,
converges to that point. -/
public theorem mem_closure_iff_exists_net_tendsto {X : Type u} [TopologicalSpace X]
    {C : Set X} {x : X} :
    x ∈ closure C ↔
      ∃ (A : Type u) (_ : Preorder A) (_ : IsDirectedOrder A) (_ : Nonempty A)
        (ξ : A → C), Tendsto (fun a ↦ (ξ a : X)) atTop (nhds x) := by
  constructor
  · intro hx
    -- Build the net by choosing one point of `C` in each neighborhood of `x`.
    exact exists_tendsto_subtype_of_mem_closure hx
  · rintro ⟨A, hPreorder, hDirected, hNonempty, ξ, hξ⟩
    have hNeBot : NeBot (@atTop A hPreorder) :=
      atTop_neBot_iff.mpr ⟨hNonempty, hDirected⟩
    -- A convergent net whose values lie in `C` has limit in `closure C`.
    exact @mem_closure_of_tendsto X _ A x C _ _ hNeBot hξ <|
      Filter.Eventually.of_forall fun a ↦ (ξ a).2

end
