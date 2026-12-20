/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.Push

/-!
# Connected sets and open separations

A space admits a cover by two disjoint nonempty open sets exactly when its
universal set fails to be preconnected. For a nonempty subset, disconnectedness
is equivalent to such a separation by restrictions of ambient open sets.
Two points lie in the same connected component exactly when a connected set
contains both of them.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 7, Section 2
  (the separation criterion for nonempty subsets of metric spaces).
-/

@[expose] public section

/-- A topological space admits a separation into disjoint nonempty open sets exactly when its
universal set is not preconnected. -/
theorem exists_open_separation_iff_not_isPreconnected_univ
    (Y : Type*) [TopologicalSpace Y] :
    (∃ V W : Set Y, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧
      V ∪ W = Set.univ) ↔ ¬ IsPreconnected (Set.univ : Set Y) := by
  constructor
  · intro h hpre
    rcases h with ⟨V, W, hVopen, hWopen, hVnonempty, hWnonempty, hdisj, hUnion⟩
    have hsub : (Set.univ : Set Y) ⊆ V ∪ W := by
      intro x hx
      have hUnion' : (Set.univ : Set Y) = V ∪ W := by
        symm
        exact hUnion
      simpa [hUnion'] using hx
    have hVnonempty' : ((Set.univ : Set Y) ∩ V).Nonempty := by
      simpa using hVnonempty
    have hWnonempty' : ((Set.univ : Set Y) ∩ W).Nonempty := by
      simpa using hWnonempty
    have hpre' : ((Set.univ : Set Y) ∩ (V ∩ W)).Nonempty :=
      hpre V W hVopen hWopen hsub hVnonempty' hWnonempty'
    rcases hpre' with ⟨x, hx⟩
    have hxV : x ∈ V := by
      exact hx.2.1
    have hxW : x ∈ W := by
      exact hx.2.2
    exact (hdisj.notMem_of_mem_left hxV) hxW
  · intro hnot
    classical
    have hnot' :
        ∃ V W : Set Y, IsOpen V ∧ IsOpen W ∧ (Set.univ : Set Y) ⊆ V ∪ W ∧
          ((Set.univ : Set Y) ∩ V).Nonempty ∧ ((Set.univ : Set Y) ∩ W).Nonempty ∧
            ¬ ((Set.univ : Set Y) ∩ (V ∩ W)).Nonempty := by
      simpa [IsPreconnected] using hnot
    rcases hnot' with ⟨V, W, hVopen, hWopen, hsub, hVnonempty, hWnonempty, hinterempty⟩
    have hUnion : V ∪ W = (Set.univ : Set Y) := by
      exact Set.eq_univ_of_univ_subset hsub
    have hVnonempty' : V.Nonempty := by
      simpa using hVnonempty
    have hWnonempty' : W.Nonempty := by
      simpa using hWnonempty
    have hinterempty' : ¬ (V ∩ W).Nonempty := by
      simpa using hinterempty
    have hinter : V ∩ W = (∅ : Set Y) := by
      exact (Set.not_nonempty_iff_eq_empty).1 hinterempty'
    have hdisj : Disjoint V W := by
      exact (Set.disjoint_iff_inter_eq_empty).2 hinter
    refine ⟨V, W, hVopen, hWopen, hVnonempty', hWnonempty', hdisj, ?_⟩
    exact hUnion

/-- A point belongs to the connected component of another point exactly when a connected set
contains both points. -/
theorem mem_connectedComponent_iff_exists_isConnected
    {X : Type*} [TopologicalSpace X] {x y : X} :
    y ∈ connectedComponent x ↔ ∃ C : Set X, IsConnected C ∧ x ∈ C ∧ y ∈ C := by
  constructor
  · intro hy
    exact ⟨connectedComponent x, isConnected_connectedComponent, mem_connectedComponent, hy⟩
  · rintro ⟨C, hC, hxC, hyC⟩
    exact hC.subset_connectedComponent hxC hyC

/-- A nonempty subset of a topological space is disconnected exactly when two ambient open
sets restrict to a disjoint nonempty cover of the subset. -/
theorem not_isConnected_iff_exists_open_separation {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : S.Nonempty) :
    ¬ IsConnected S ↔
      ∃ U₁ U₂ : Set X,
        IsOpen U₁ ∧ IsOpen U₂ ∧
          U₁ ∩ U₂ ∩ S = (∅ : Set X) ∧
          (U₁ ∩ S).Nonempty ∧ (U₂ ∩ S).Nonempty ∧
          S = (U₁ ∩ S) ∪ (U₂ ∩ S) := by
  classical
  have hconn : ¬ IsConnected S ↔ ¬ IsPreconnected S := by
    constructor
    · intro h
      exact fun hpre => h ⟨hS, hpre⟩
    · intro hpre
      exact fun hconn => hpre hconn.2
  constructor
  · intro hdisc
    have hpre : ¬ IsPreconnected S := hconn.mp hdisc
    have hpre' :
        ∃ U₁ U₂ : Set X,
          IsOpen U₁ ∧ IsOpen U₂ ∧ S ⊆ U₁ ∪ U₂ ∧
            (S ∩ U₁).Nonempty ∧ (S ∩ U₂).Nonempty ∧
            S ∩ (U₁ ∩ U₂) = (∅ : Set X) := by
      classical
      have hpre'' :
          ¬ ∀ U₁ U₂ : Set X,
            IsOpen U₁ → IsOpen U₂ → S ⊆ U₁ ∪ U₂ →
              (S ∩ U₁).Nonempty → (S ∩ U₂).Nonempty →
              (S ∩ (U₁ ∩ U₂)).Nonempty := by
        simpa [IsPreconnected] using hpre
      push Not at hpre''
      exact hpre''
    rcases hpre' with
      ⟨U₁, U₂, hU₁open, hU₂open, hcover, hU₁ne, hU₂ne, hdisj⟩
    have hdisj' : U₁ ∩ U₂ ∩ S = (∅ : Set X) := by
      simpa [Set.inter_assoc, Set.inter_comm] using hdisj
    refine ⟨U₁, U₂, hU₁open, hU₂open, hdisj', ?_, ?_, ?_⟩
    · simpa [Set.inter_comm] using hU₁ne
    · simpa [Set.inter_comm] using hU₂ne
    · apply subset_antisymm
      · intro x hx
        have hx' : x ∈ U₁ ∪ U₂ := hcover hx
        rcases hx' with hxU₁ | hxU₂
        · exact Or.inl ⟨hxU₁, hx⟩
        · exact Or.inr ⟨hxU₂, hx⟩
      · intro x hx
        rcases hx with hx | hx
        · exact hx.2
        · exact hx.2
  · intro h
    rcases h with ⟨U₁, U₂, hU₁open, hU₂open, hdisj, hU₁ne, hU₂ne, hcoverEq⟩
    have hcover : S ⊆ U₁ ∪ U₂ := by
      intro x hx
      have hx' : x ∈ (U₁ ∩ S) ∪ (U₂ ∩ S) := hcoverEq ▸ hx
      rcases hx' with hx' | hx'
      · exact Or.inl hx'.1
      · exact Or.inr hx'.1
    have hpre : ¬ IsPreconnected S := by
      intro hpre
      have hinter : (U₁ ∩ U₂ ∩ S).Nonempty := by
        have h := hpre U₁ U₂ hU₁open hU₂open hcover
            (by simpa [Set.inter_comm] using hU₁ne)
            (by simpa [Set.inter_comm] using hU₂ne)
        simpa [Set.inter_assoc, Set.inter_comm] using h
      cases hdisj ▸ hinter with
      | intro x hx => cases hx
    exact hconn.mpr hpre

end

open Set Filter Topology in
/-- Equality of two continuous maps propagates from one point of a preconnected
set if every coincidence extends to a relative neighborhood. -/
public theorem IsPreconnected.eqOn_of_eventuallyEq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {S : Set X}
    {f g : X → Y} {x : X} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hx : x ∈ S) (he : f x = g x)
    (hl : ∀ y ∈ S, f y = g y → f =ᶠ[𝓝[S] y] g) :
    EqOn f g S := by
  let B := {y : S | f y = g y}
  let hpre : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hc : IsClosed B :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hf)
      (continuousOn_iff_continuous_domRestrict.mp hg)
  have ho : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have h := hl y y.property hy
    rw [← map_nhds_subtype_val] at h
    exact h
  have hb := IsClopen.eq_univ (s := B) ⟨hc, ho⟩ ⟨⟨x, hx⟩, he⟩
  exact fun y hy => show (⟨y, hy⟩ : S) ∈ B from hb.symm ▸ Set.mem_univ _
