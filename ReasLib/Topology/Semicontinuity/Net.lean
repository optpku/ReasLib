/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Upper semicontinuity and limits of nets

A function into a complete linear order is upper semicontinuous at a point
if and only if the limsup of its values along each net converging to that
point is at most the function value there. If upper semicontinuity fails,
one can choose a point with value above a fixed threshold in each
neighborhood. Reverse inclusion orders these neighborhoods into a directed
set, giving a convergent net whose limsup violates the bound.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 1.
-/

open Filter

universe u v w

private lemma point_mem_of_frequently {X : Type u} [TopologicalSpace X] {x : X}
    {P : X → Prop} (hP : ∃ᶠ z in nhds x, P z) {U : Set X} (hU : U ∈ nhds x) :
    ∃ z, z ∈ U ∧ P z := by
  obtain ⟨z, hzP, hzU⟩ := (hP.and_eventually hU).exists
  exact ⟨z, hzU, hzP⟩

private abbrev NeighborhoodIndex {X : Type u} [TopologicalSpace X] (x : X) :=
  {U : Set X // U ∈ nhds x}

private abbrev NeighborhoodIndex.carrier {X : Type u} [TopologicalSpace X] {x : X}
    (U : NeighborhoodIndex x) : Set X :=
  U.val

private lemma NeighborhoodIndex.mem_nhds {X : Type u} [TopologicalSpace X] {x : X}
    (U : NeighborhoodIndex x) : U.carrier ∈ nhds x :=
  U.property

private lemma NeighborhoodIndex.nonempty {X : Type u} [TopologicalSpace X] (x : X) :
    Nonempty (NeighborhoodIndex x) :=
  ⟨⟨Set.univ, Filter.univ_mem⟩⟩

@[implicit_reducible]
private def NeighborhoodIndex.le {X : Type u} [TopologicalSpace X] {x : X} :
    LE (NeighborhoodIndex x) :=
  ⟨fun U W ↦ W.carrier ⊆ U.carrier⟩

@[implicit_reducible]
private def NeighborhoodIndex.preorder {X : Type u} [TopologicalSpace X] {x : X} :
    Preorder (NeighborhoodIndex x) where
  toLE := NeighborhoodIndex.le
  lt U W := W.carrier ⊆ U.carrier ∧ ¬ (U.carrier ⊆ W.carrier)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hUV hVW := Set.Subset.trans hVW hUV

private def NeighborhoodIndex.inter {X : Type u} [TopologicalSpace X] {x : X}
    (U W : NeighborhoodIndex x) : NeighborhoodIndex x :=
  ⟨U.carrier ∩ W.carrier, Filter.inter_mem U.mem_nhds W.mem_nhds⟩

private lemma NeighborhoodIndex.directed {X : Type u} [TopologicalSpace X] {x : X} :
    @IsDirectedOrder (NeighborhoodIndex x) (NeighborhoodIndex.preorder (x := x)).toLE :=
  ⟨fun U W ↦ ⟨U.inter W, Set.inter_subset_left, Set.inter_subset_right⟩⟩

private lemma NeighborhoodIndex.directed_ulift {X : Type u} [TopologicalSpace X] {x : X} :
    @IsDirectedOrder (ULift.{v} (NeighborhoodIndex x))
      (@Preorder.lift _ _ NeighborhoodIndex.preorder ULift.down).toLE := by
  refine ⟨fun U W ↦ ?_⟩
  obtain ⟨V, hUV, hWV⟩ :=
    (NeighborhoodIndex.directed (x := x)).directed U.down W.down
  exact ⟨ULift.up V, hUV, hWV⟩

private noncomputable def badUpperNet {X : Type u} [TopologicalSpace X]
    {Y : Type w} [Preorder Y] {f : X → Y} {x : X} {y : Y}
    (hfreq : ∃ᶠ z in nhds x, y ≤ f z) (U : NeighborhoodIndex x) : X :=
  (point_mem_of_frequently hfreq U.mem_nhds).choose

private lemma badUpperNet_mem {X : Type u} [TopologicalSpace X]
    {Y : Type w} [Preorder Y] {f : X → Y} {x : X} {y : Y}
    (hfreq : ∃ᶠ z in nhds x, y ≤ f z) (U : NeighborhoodIndex x) :
    badUpperNet hfreq U ∈ U.carrier :=
  (point_mem_of_frequently hfreq U.mem_nhds).choose_spec.1

private lemma le_badUpperNet {X : Type u} [TopologicalSpace X]
    {Y : Type w} [Preorder Y] {f : X → Y} {x : X} {y : Y}
    (hfreq : ∃ᶠ z in nhds x, y ≤ f z) (U : NeighborhoodIndex x) :
    y ≤ f (badUpperNet hfreq U) :=
  (point_mem_of_frequently hfreq U.mem_nhds).choose_spec.2

private lemma tendsto_liftedBadUpperNet {X : Type u} [TopologicalSpace X]
    {Y : Type w} [Preorder Y] {f : X → Y} {x : X} {y : Y}
    (hfreq : ∃ᶠ z in nhds x, y ≤ f z) :
    Tendsto (fun U : ULift.{v} (NeighborhoodIndex x) ↦ badUpperNet hfreq U.down)
      (@atTop _ (@Preorder.lift _ _ NeighborhoodIndex.preorder ULift.down)) (nhds x) := by
  rw [Filter.tendsto_def]
  intro U hU
  apply (@Filter.mem_atTop_sets _
    (@Preorder.lift (ULift.{v} (NeighborhoodIndex x)) _ NeighborhoodIndex.preorder ULift.down) NeighborhoodIndex.directed_ulift
    ((NeighborhoodIndex.nonempty x).map ULift.up) _).mpr
  exact ⟨ULift.up ⟨U, hU⟩, fun W hW ↦ hW (badUpperNet_mem hfreq W.down)⟩

/-- A function into a complete linear order is upper semicontinuous at `x` if and only if
the limsup of its values along every net converging to `x` is at most `f x`. -/
public theorem upperSemicontinuousAt_iff_net_limsup_le
    {X : Type u} [TopologicalSpace X] {Y : Type w} [CompleteLinearOrder Y]
    {f : X → Y} {x : X} :
    UpperSemicontinuousAt f x ↔
      ∀ {A : Type (max u v)} [Preorder A] [IsDirectedOrder A] (ξ : A → X),
        Tendsto ξ atTop (nhds x) → limsup (f ∘ ξ) atTop ≤ f x := by
  constructor
  · intro h A _ _ ξ hξ
    by_cases hBot : (atTop : Filter A) = ⊥
    · rw [hBot, Filter.limsup_bot]
      exact bot_le
    · have hMap : NeBot (map ξ atTop) := (Filter.neBot_iff.mpr hBot).map ξ
      have hCobounded : (map ξ atTop).IsCoboundedUnder (· ≤ ·) f :=
        IsCoboundedUnder.of_frequently_ge
          (@Frequently.of_forall _ _ hMap (fun z ↦ ⊥ ≤ f z) fun _ ↦ bot_le)
      have hBounded : (nhds x).IsBoundedUnder (· ≤ ·) f :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ ↦ le_top)
      exact (hξ.limsup_comp_le_limsup hCobounded hBounded).trans h.limsup_le
  · intro h
    rw [upperSemicontinuousAt_iff]
    intro y hy
    by_contra hyEvent
    have hyFreq : ∃ᶠ z in nhds x, y ≤ f z := by
      simpa only [not_lt] using Filter.not_eventually.mp hyEvent
    let ξ : ULift.{v} (NeighborhoodIndex x) → X := fun U ↦ badUpperNet hyFreq U.down
    let order : Preorder (ULift.{v} (NeighborhoodIndex x)) :=
      @Preorder.lift _ _ NeighborhoodIndex.preorder ULift.down
    have hDirected : @IsDirectedOrder _ order.toLE := NeighborhoodIndex.directed_ulift
    have hLimsup : limsup (f ∘ ξ) (@atTop _ order) ≤ f x :=
      @h _ order hDirected ξ (tendsto_liftedBadUpperNet hyFreq)
    have hNeBot : NeBot (@atTop _ order) :=
      (@Filter.atTop_neBot_iff _ order).mpr
        ⟨(NeighborhoodIndex.nonempty x).map ULift.up, hDirected⟩
    have hyLe : y ≤ limsup (f ∘ ξ) (@atTop _ order) :=
      le_limsup_of_frequently_le'
        (@Frequently.of_forall _ _ hNeBot (fun U ↦ y ≤ f (ξ U))
          fun U ↦ le_badUpperNet hyFreq U.down)
    exact (not_le_of_gt hy) (hyLe.trans hLimsup)
