/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.ContinuousOn

/-!
# Continuity on neighborhoods and subspaces

Continuity at a point between pseudometric spaces is equivalent to the existence
of an open neighborhood of the point mapping into each open neighborhood of its
image. For real-valued maps on a subset, it suffices to check relative openness
of preimages of intervals with rational endpoints.

Continuity at an ambient point passes to a domain restriction. A continuous
left inverse of a map also lets one deduce continuity on the image of a set
from continuity of the composite on the set.

## References

* Jiri Lebl, *Introduction to Real Analysis, Volume I*, Chapter 7, Section 7.5.
-/

@[expose] public section

open Filter Topology

/-- A map between pseudo-metric spaces is continuous at a point exactly when every open
neighborhood of its value contains the image of an open neighborhood of that point. -/
theorem continuousAt_iff_exists_open_subset_preimage
    {X : Type*} [PseudoMetricSpace X] {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} {c : X} :
    ContinuousAt f c ↔
      ∀ ⦃U : Set Y⦄, IsOpen U → f c ∈ U →
        ∃ V : Set X, IsOpen V ∧ c ∈ V ∧ V ⊆ f ⁻¹' U := by
  constructor
  · intro hf U hU hfc
    have hpre : f ⁻¹' U ∈ 𝓝 c := hf.preimage_mem_nhds (IsOpen.mem_nhds hU hfc)
    rcases mem_nhds_iff.1 hpre with ⟨V, hVsubset, hVopen, hVc⟩
    exact ⟨V, hVopen, hVc, hVsubset⟩
  · intro hU
    refine Filter.tendsto_def.2 ?_
    intro s hs
    rcases mem_nhds_iff.1 hs with ⟨U, hUsubset, hUopen, hfcU⟩
    rcases hU hUopen hfcU with ⟨V, hVopen, hVc, hVsubset⟩
    have hVmem : V ∈ 𝓝 c := hVopen.mem_nhds hVc
    have hVs : V ⊆ f ⁻¹' s := by
      intro x hx
      exact hUsubset (hVsubset hx)
    exact mem_of_superset hVmem hVs

/-- A real-valued map on a topological space is continuous on `C` if the preimage of every
open interval with rational endpoints is relatively open in `C`. -/
lemma Real.continuousOn_of_preimage_eq_open_inter_rat
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} {C : Set X}
    (hopen :
      ∀ a b : ℚ, a < b → ∃ U : Set X, IsOpen U ∧ C ∩ f ⁻¹' Set.Ioo (a : ℝ) (b : ℝ) = C ∩ U) :
    ContinuousOn f C := by
  -- We prove continuity of the restricted map by checking preimages of a rational interval basis.
  rw [continuousOn_iff_continuous_domRestrict]
  refine Real.isTopologicalBasis_Ioo_rat.continuous_iff.2 ?_
  intro s hs
  rcases Set.mem_iUnion.1 hs with ⟨a, hs⟩
  rcases Set.mem_iUnion.1 hs with ⟨b, hs⟩
  rcases Set.mem_iUnion.1 hs with ⟨hab, hs⟩
  rw [Set.mem_singleton_iff] at hs
  subst hs
  rcases hopen a b hab with ⟨U, hUOpen, hEq⟩
  have hPreimage :
      (C.domRestrict f) ⁻¹' Set.Ioo (a : ℝ) (b : ℝ) = Subtype.val ⁻¹' U := by
    ext x
    constructor
    · intro hx
      have hx' : x.1 ∈ C ∩ f ⁻¹' Set.Ioo (a : ℝ) (b : ℝ) := ⟨x.2, hx⟩
      rw [hEq] at hx'
      exact hx'.2
    · intro hx
      have hx' : x.1 ∈ C ∩ U := ⟨x.2, hx⟩
      rw [← hEq] at hx'
      exact hx'.2
  rw [hPreimage]
  exact hUOpen.preimage continuous_subtype_val

/-- If a map is continuous at the ambient point underlying `x : E`, its restriction
to `E` is continuous at `x` in the subtype topology. -/
theorem ContinuousAt.restrict_domain
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (E : Set X) {x : E} (hf : ContinuousAt f (x : X)) :
    ContinuousAt (E.domRestrict f) x :=
  hf.comp continuousAt_subtype_val

/-- If f ∘ A is continuous on s and A has a continuous left inverse, then f is
continuous on A '' s. -/
lemma ContinuousOn.of_comp_leftInverse {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ]
    {A : α → β} {g : β → α} {f : β → γ} {s : Set α} {t : Set β}
    (hcont : ContinuousOn (fun x => f (A x)) s)
    (hleft : Function.LeftInverse g A)
    (ht : t = A '' s)
    (hg : Continuous g) :
    ContinuousOn f t := by
  have hmaps : Set.MapsTo g t s := by
    intro y hy
    rcases (by simpa [ht] using hy) with ⟨x, hx, rfl⟩
    simpa [hleft x] using hx
  have hcomp :
      ContinuousOn (fun y => f (A (g y))) t :=
    hcont.comp (s := t) hg.continuousOn hmaps
  have hEq : Set.EqOn (fun y => f (A (g y))) f t := by
    intro y hy
    rcases (by simpa [ht] using hy) with ⟨x, hx, rfl⟩
    simp [hleft x]
  exact hcomp.congr hEq.symm
