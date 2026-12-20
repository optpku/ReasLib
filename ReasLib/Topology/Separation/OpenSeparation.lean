/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Open separations of disconnected subsets

A nonempty subset of a pseudometric space is disconnected precisely when it
can be covered by two ambient open sets whose intersections with the subset
are nonempty and disjoint. The characterization follows from the definition
of preconnectedness and the nonemptiness hypothesis.
-/

public section

/-- A nonempty metric subset is disconnected exactly when it admits two open ambient sets that separate it. -/
lemma disconnected_iff_exists_open_separation {X : Type*} [PseudoMetricSpace X]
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

