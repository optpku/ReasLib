/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Barrier functions on closed sets

`IsBarrierFunctionOn` describes a continuous real-valued function on the nonempty
interior of a closed set that tends to positive infinity along interior sequences
converging to the frontier. Adding two barriers on the interior of the intersection
gives a barrier for the intersection when that interior is nonempty.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 1.
-/

public section

open Filter Set Topology

universe u

variable {α : Type u} [TopologicalSpace α]

/-- A barrier function for `𝓕` is a bundled continuous map `F : C(interior 𝓕, ℝ)` on the
interior of a closed set `𝓕` with nonempty interior. Along every sequence in `interior 𝓕`
converging in the ambient space to a boundary point of `𝓕`, the values of `F` tend to
positive infinity. -/
class IsBarrierFunctionOn (𝓕 : Set α) (F : C(interior 𝓕, ℝ)) : Prop
    extends Fact (IsClosed 𝓕) where
  /-- The set `𝓕` has nonempty interior. -/
  interior_nonempty : (interior 𝓕).Nonempty
  /-- The values of `F` tend to positive infinity along any interior sequence whose ambient
  limit lies in the frontier of `𝓕`. -/
  tendsTo_atTop_of_tendsto_frontier (x : ℕ → interior 𝓕) {xBar : α}
      (hx : Tendsto (fun k ↦ (x k : α)) atTop (nhds xBar))
      (hxBar : xBar ∈ frontier 𝓕) :
      Tendsto (fun k ↦ F (x k)) atTop atTop

attribute [instance] IsBarrierFunctionOn.toFact

namespace IsBarrierFunctionOn

/-- A set admitting a barrier function is closed. -/
theorem isClosed {𝓕 : Set α} {F : C(interior 𝓕, ℝ)}
    (hF : IsBarrierFunctionOn 𝓕 F) :
    IsClosed 𝓕 :=
  hF.toFact.out

/-- A set admitting a barrier function has interior distinct from the empty set. -/
theorem interior_ne_empty {𝓕 : Set α} {F : C(interior 𝓕, ℝ)}
    (hF : IsBarrierFunctionOn 𝓕 F) :
    interior 𝓕 ≠ ∅ :=
  hF.interior_nonempty.ne_empty

variable {𝓕₁ 𝓕₂ : Set α}
variable (F₁ : C(interior 𝓕₁, ℝ)) (F₂ : C(interior 𝓕₂, ℝ))

/-- Restrict both summands to `interior (𝓕₁ ∩ 𝓕₂)` and add them there. -/
private abbrev interAdd : C(interior (𝓕₁ ∩ 𝓕₂), ℝ) :=
  F₁.comp (ContinuousMap.inclusion (interior_mono (inter_subset_left (t := 𝓕₂)))) +
    F₂.comp (ContinuousMap.inclusion (interior_mono (inter_subset_right (s := 𝓕₁))))

/-- A point in the closure of a closed set lies either in its
interior or on its frontier. -/
private lemma mem_interior_or_frontier_of_mem_closure_of_closed
    {s : Set α} (hs : IsClosed s) {x : α} (hx : x ∈ closure s) :
    x ∈ interior s ∨ x ∈ frontier s := by
  have hx' : x ∈ s := by
    simpa [hs.closure_eq] using hx
  -- Closedness lets us turn the closure statement into the standard interior/frontier dichotomy.
  by_cases hfront : x ∈ frontier s
  · exact Or.inr hfront
  · exact Or.inl ((mem_interior_iff_notMem_frontier hx').2 hfront)

/-- If a sequence in a smaller interior converges to a point that
is still interior to the larger set, continuity gives a finite limit for the restricted summand. -/
private lemma tendsto_restricted_summand_of_mem_interior
    {s 𝓕 : Set α} (F : C(interior 𝓕, ℝ)) (hsub : interior s ⊆ interior 𝓕)
    (x : ℕ → interior s) {xBar : α}
    (hx : Tendsto (fun k ↦ (x k : α)) atTop (nhds xBar))
    (hxBar : xBar ∈ interior 𝓕) :
    Tendsto (fun k ↦ F ⟨x k, hsub (x k).property⟩)
      atTop (nhds (F ⟨xBar, hxBar⟩)) := by
  let xF : ℕ → interior 𝓕 := fun k ↦ ⟨x k, hsub (x k).property⟩
  have hxF : Tendsto xF atTop (nhds ⟨xBar, hxBar⟩) := by
    -- Passing to the subtype keeps exactly the same ambient convergence.
    apply tendsto_subtype_rng.mpr
    simpa [xF] using hx
  -- Continuity of the map transports the convergence to a finite real limit.
  exact F.continuous.continuousAt.tendsto.comp hxF

/-- The pointwise sum of two barrier functions, restricted to `interior (𝓕₁ ∩ 𝓕₂)`, diverges to
`+∞` along sequences in that interior converging to a boundary point of `𝓕₁ ∩ 𝓕₂`. -/
-- Proof sketch: use `frontier_inter_subset` to reduce a boundary point of `𝓕₁ ∩ 𝓕₂` to the
-- boundary of one factor or the other, apply the corresponding barrier property there, and combine
-- it with continuity of the remaining summand using the standard `atTop` addition lemmas.
private theorem add_inter_tendsTo_atTop_of_tendsto_frontier
    (h₁ : IsBarrierFunctionOn 𝓕₁ F₁)
    (h₂ : IsBarrierFunctionOn 𝓕₂ F₂)
    (x : ℕ → interior (𝓕₁ ∩ 𝓕₂)) {xBar : α}
    (hx : Tendsto (fun k ↦ (x k : α)) atTop (nhds xBar))
    (hxBar : xBar ∈ frontier (𝓕₁ ∩ 𝓕₂)) :
    Tendsto
      (fun k : ℕ ↦ interAdd F₁ F₂ (x k))
      atTop (atTop : Filter ℝ) := by
  let x₁ : ℕ → interior 𝓕₁ := fun k ↦ ⟨x k, interior_mono inter_subset_left (x k).property⟩
  let x₂ : ℕ → interior 𝓕₂ := fun k ↦ ⟨x k, interior_mono inter_subset_right (x k).property⟩
  have hx₁ : Tendsto (fun k ↦ (x₁ k : α)) atTop (nhds xBar) := by
    simpa [x₁] using hx
  have hx₂ : Tendsto (fun k ↦ (x₂ k : α)) atTop (nhds xBar) := by
    simpa [x₂] using hx
  have hxCases :
      xBar ∈ frontier 𝓕₁ ∩ closure 𝓕₂ ∪ closure 𝓕₁ ∩ frontier 𝓕₂ :=
    (frontier_inter_subset 𝓕₁ 𝓕₂) hxBar
  -- Restrict the common-interior sequence to each factor so the two barrier hypotheses apply.
  rcases hxCases with hxLeft | hxRight
  · rcases hxLeft with ⟨hxBar₁, hxBar₂Closure⟩
    have hF₁ :
        Tendsto (fun k ↦ F₁ (x₁ k)) atTop (atTop : Filter ℝ) :=
      h₁.tendsTo_atTop_of_tendsto_frontier x₁ hx₁ hxBar₁
    -- The left summand blows up and the right summand is either
    -- still finite by continuity or also blows up on its own frontier.
    rcases mem_interior_or_frontier_of_mem_closure_of_closed h₂.isClosed hxBar₂Closure with
      hxBar₂ | hxBar₂
    · have hF₂ :
          Tendsto (fun k ↦ F₂ (x₂ k)) atTop (nhds (F₂ ⟨xBar, hxBar₂⟩)) := by
        simpa [x₂] using
          tendsto_restricted_summand_of_mem_interior F₂
            (interior_mono inter_subset_right) x hx hxBar₂
      have hsum :
          Tendsto (fun k ↦ F₁ (x₁ k) + F₂ (x₂ k)) atTop (atTop : Filter ℝ) :=
        hF₁.atTop_add hF₂
      simpa [interAdd, ContinuousMap.inclusion, Set.inclusion, x₁, x₂] using hsum
    · have hF₂ :
          Tendsto (fun k ↦ F₂ (x₂ k)) atTop (atTop : Filter ℝ) :=
        h₂.tendsTo_atTop_of_tendsto_frontier x₂ hx₂ hxBar₂
      have hle : (fun k ↦ F₁ (x₁ k)) ≤ᶠ[atTop] fun k ↦ F₁ (x₁ k) + F₂ (x₂ k) := by
        filter_upwards [hF₂.eventually (eventually_ge_atTop 0)] with k hk
        exact le_add_of_nonneg_right hk
      have hsum :
          Tendsto (fun k ↦ F₁ (x₁ k) + F₂ (x₂ k)) atTop (atTop : Filter ℝ) :=
        tendsto_atTop_mono' atTop hle hF₁
      simpa [interAdd, ContinuousMap.inclusion, Set.inclusion, x₁, x₂] using hsum
  · rcases hxRight with ⟨hxBar₁Closure, hxBar₂⟩
    have hF₂ :
        Tendsto (fun k ↦ F₂ (x₂ k)) atTop (atTop : Filter ℝ) :=
      h₂.tendsTo_atTop_of_tendsto_frontier x₂ hx₂ hxBar₂
    -- The symmetric branch interchanges the roles of the two factors.
    rcases mem_interior_or_frontier_of_mem_closure_of_closed h₁.isClosed hxBar₁Closure with
      hxBar₁ | hxBar₁
    · have hF₁ :
          Tendsto (fun k ↦ F₁ (x₁ k)) atTop (nhds (F₁ ⟨xBar, hxBar₁⟩)) := by
        simpa [x₁] using
          tendsto_restricted_summand_of_mem_interior F₁
            (interior_mono inter_subset_left) x hx hxBar₁
      have hsum :
          Tendsto (fun k ↦ F₁ (x₁ k) + F₂ (x₂ k)) atTop (atTop : Filter ℝ) :=
        hF₁.add_atTop hF₂
      simpa [interAdd, ContinuousMap.inclusion, Set.inclusion, x₁, x₂] using hsum
    · have hF₁ :
          Tendsto (fun k ↦ F₁ (x₁ k)) atTop (atTop : Filter ℝ) :=
        h₁.tendsTo_atTop_of_tendsto_frontier x₁ hx₁ hxBar₁
      have hle : (fun k ↦ F₂ (x₂ k)) ≤ᶠ[atTop] fun k ↦ F₁ (x₁ k) + F₂ (x₂ k) := by
        filter_upwards [hF₁.eventually (eventually_ge_atTop 0)] with k hk
        exact le_add_of_nonneg_left hk
      have hsum :
          Tendsto (fun k ↦ F₁ (x₁ k) + F₂ (x₂ k)) atTop (atTop : Filter ℝ) :=
        tendsto_atTop_mono' atTop hle hF₂
      simpa [interAdd, ContinuousMap.inclusion, Set.inclusion, x₁, x₂] using hsum

/-- If `F₁` and `F₂` are barrier functions for `𝓕₁` and `𝓕₂` and
`interior (𝓕₁ ∩ 𝓕₂)` is nonempty, then their pointwise sum, restricted to the common interior,
is a barrier function for `𝓕₁ ∩ 𝓕₂`. -/
theorem add_inter
    (h₁ : IsBarrierFunctionOn 𝓕₁ F₁)
    (h₂ : IsBarrierFunctionOn 𝓕₂ F₂)
    (hinter : (interior (𝓕₁ ∩ 𝓕₂)).Nonempty) :
    IsBarrierFunctionOn (𝓕₁ ∩ 𝓕₂)
      (F₁.comp (ContinuousMap.inclusion (interior_mono (inter_subset_left (t := 𝓕₂)))) +
        F₂.comp (ContinuousMap.inclusion (interior_mono (inter_subset_right (s := 𝓕₁))))) := by
  change IsBarrierFunctionOn (𝓕₁ ∩ 𝓕₂) (interAdd F₁ F₂)
  refine
    { toFact := ⟨h₁.isClosed.inter h₂.isClosed⟩
      interior_nonempty := hinter
      tendsTo_atTop_of_tendsto_frontier := ?_ }
  intro x xBar hx hxBar
  exact add_inter_tendsTo_atTop_of_tendsto_frontier F₁ F₂ h₁ h₂ x hx hxBar

/-- When the common interior is nonempty, the sum of two barrier functions restricted to that
interior is a barrier function for the intersection. -/
instance instAddInter
    [h₁ : IsBarrierFunctionOn 𝓕₁ F₁]
    [h₂ : IsBarrierFunctionOn 𝓕₂ F₂]
    [Fact ((interior (𝓕₁ ∩ 𝓕₂)).Nonempty)] :
    IsBarrierFunctionOn (𝓕₁ ∩ 𝓕₂)
      (F₁.comp (ContinuousMap.inclusion (interior_mono (inter_subset_left (t := 𝓕₂)))) +
        F₂.comp (ContinuousMap.inclusion (interior_mono (inter_subset_right (s := 𝓕₁))))) :=
  add_inter F₁ F₂ h₁ h₂ Fact.out

end IsBarrierFunctionOn
