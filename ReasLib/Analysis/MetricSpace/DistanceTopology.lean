/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations
import Mathlib.Tactic.FieldSimp

/-!
# Comparing real-valued distance functions

Open sets, closed sets, and Cauchy sequences can be defined by distance inequalities
for any real-valued function of two points. If two such functions bound each other
up to positive constants, they give the same open sets, closed sets, and Cauchy
sequences. Rescaling ball radii and Cauchy tolerances gives the equivalences.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

@[expose] public section

/-- A set is open for a raw distance if every point of the set is the center
of a strict ball of positive radius contained in the set. -/
def IsOpenForDist {α : Type*} (d : α → α → ℝ) (s : Set α) : Prop :=
  ∀ x ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ y, d x y < ε → y ∈ s

/-- A set is closed for a raw distance if its complement is open for that distance. -/
def IsClosedForDist {α : Type*} (d : α → α → ℝ) (s : Set α) : Prop :=
  IsOpenForDist d sᶜ

/-- A sequence is Cauchy for a raw distance if for every positive tolerance,
all pairs of terms beyond some index have distance less than that tolerance. -/
def CauchySeqForDist {α : Type*} (d : α → α → ℝ) (u : ℕ → α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → d (u m) (u n) < ε

/-- Two-sided bounds between distance functions give equivalent open/closed/Cauchy notions. -/
lemma isOpen_isClosed_cauchy_equiv_of_two_sided_bounds {α : Type*}
    {d₁ d₂ : α → α → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbound : ∀ x y, c₁ * d₁ x y ≤ d₂ x y ∧ d₂ x y ≤ c₂ * d₁ x y) :
    (∀ s : Set α, IsOpenForDist d₂ s ↔ IsOpenForDist d₁ s) ∧
      (∀ s : Set α, IsClosedForDist d₂ s ↔ IsClosedForDist d₁ s) ∧
        (∀ u : ℕ → α, CauchySeqForDist d₂ u ↔ CauchySeqForDist d₁ u) := by
  have hopen : ∀ s : Set α, IsOpenForDist d₂ s ↔ IsOpenForDist d₁ s := by
    intro s
    constructor
    · intro hs x hx
      rcases hs x hx with ⟨ε, hεpos, hε⟩
      have hεpos' : 0 < ε / c₂ := div_pos hεpos hc₂
      refine ⟨ε / c₂, hεpos', ?_⟩
      intro y hy
      have hle : d₂ x y ≤ c₂ * d₁ x y := (hbound x y).2
      have hy' : d₂ x y < ε := by
        have h := mul_lt_mul_of_pos_left hy hc₂
        have hc₂ne : c₂ ≠ 0 := ne_of_gt hc₂
        have h' : c₂ * (ε / c₂) = ε := by field_simp [hc₂ne]
        exact lt_of_le_of_lt hle (by simpa [h'] using h)
      exact hε y hy'
    · intro hs x hx
      rcases hs x hx with ⟨ε, hεpos, hε⟩
      have hεpos' : 0 < c₁ * ε := mul_pos hc₁ hεpos
      refine ⟨c₁ * ε, hεpos', ?_⟩
      intro y hy
      have hle : c₁ * d₁ x y ≤ d₂ x y := (hbound x y).1
      have hy' : d₁ x y < ε := by
        have : c₁ * d₁ x y < c₁ * ε := lt_of_le_of_lt hle hy
        exact (lt_of_mul_lt_mul_left this (le_of_lt hc₁))
      exact hε y hy'
  have hclosed : ∀ s : Set α, IsClosedForDist d₂ s ↔ IsClosedForDist d₁ s := by
    intro s
    simpa [IsClosedForDist] using (hopen sᶜ)
  have hcauchy : ∀ u : ℕ → α, CauchySeqForDist d₂ u ↔ CauchySeqForDist d₁ u := by
    intro u
    constructor
    · intro hu ε hεpos
      have hεpos' : 0 < c₁ * ε := mul_pos hc₁ hεpos
      rcases hu (c₁ * ε) hεpos' with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro m n hm hn
      have hle : c₁ * d₁ (u m) (u n) ≤ d₂ (u m) (u n) := (hbound _ _).1
      have hdn : d₂ (u m) (u n) < c₁ * ε := hN m n hm hn
      have : d₁ (u m) (u n) < ε := by
        have : c₁ * d₁ (u m) (u n) < c₁ * ε := lt_of_le_of_lt hle hdn
        exact (lt_of_mul_lt_mul_left this (le_of_lt hc₁))
      exact this
    · intro hu ε hεpos
      have hεpos' : 0 < ε / c₂ := div_pos hεpos hc₂
      rcases hu (ε / c₂) hεpos' with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro m n hm hn
      have hle : d₂ (u m) (u n) ≤ c₂ * d₁ (u m) (u n) := (hbound _ _).2
      have hdn : d₁ (u m) (u n) < ε / c₂ := hN m n hm hn
      have : d₂ (u m) (u n) < ε := by
        have h := mul_lt_mul_of_pos_left hdn hc₂
        have hc₂ne : c₂ ≠ 0 := ne_of_gt hc₂
        have h' : c₂ * (ε / c₂) = ε := by field_simp [hc₂ne]
        exact lt_of_le_of_lt hle (by simpa [h'] using h)
      exact this
  exact ⟨hopen, hclosed, hcauchy⟩

end
