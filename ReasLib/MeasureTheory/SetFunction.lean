/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Additivity and subadditivity of set functions

This module defines finite and countable additivity for functions from
a family of sets to the extended nonnegative reals. Additivity gives a sum
formula for pairwise disjoint families whose union belongs to the domain.
The finite and countable subadditivity predicates bound the value of a set
by the sum of the values of the members of any corresponding cover.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 1.
-/

@[expose] public section

open scoped ENNReal BigOperators

universe u

namespace MeasureTheory.SetFunction

variable {Ω : Type u}

/-- A set function on `𝒜` is finitely additive if it sends each finite pairwise disjoint family
of members whose union belongs to `𝒜` to the corresponding sum of values. -/
def IsFinitelyAdditive (𝒜 : Set (Set Ω)) (μ : 𝒜 → ℝ≥0∞) : Prop :=
  ∀ ⦃n : ℕ⦄ (s : Fin n → 𝒜), Pairwise (fun i j ↦ Disjoint (s i).1 (s j).1) →
    ∀ (h_union : (⋃ i, (s i).1) ∈ 𝒜), μ ⟨⋃ i, (s i).1, h_union⟩ = ∑ i, μ (s i)

/-- For a finitely additive set function, the value on a finite pairwise disjoint union in
`𝒜` is the sum of the values on its members. -/
theorem IsFinitelyAdditive.eq_sum {𝒜 : Set (Set Ω)} {μ : 𝒜 → ℝ≥0∞}
    (hμ : IsFinitelyAdditive 𝒜 μ) ⦃n : ℕ⦄ (s : Fin n → 𝒜)
    (h_disjoint : Pairwise (fun i j ↦ Disjoint (s i).1 (s j).1))
    (h_union : (⋃ i, (s i).1) ∈ 𝒜) :
    μ ⟨⋃ i, (s i).1, h_union⟩ = ∑ i, μ (s i) :=
  hμ s h_disjoint h_union

/-- A set function on `𝒜` is `σ`-additive if it sends each countable pairwise disjoint family
of members whose union belongs to `𝒜` to the corresponding series of values. -/
def IsSigmaAdditive (𝒜 : Set (Set Ω)) (μ : 𝒜 → ℝ≥0∞) : Prop :=
  ∀ (s : ℕ → 𝒜), Pairwise (fun i j ↦ Disjoint (s i).1 (s j).1) →
    ∀ (h_union : (⋃ i, (s i).1) ∈ 𝒜), μ ⟨⋃ i, (s i).1, h_union⟩ = ∑' i, μ (s i)

/-- For a `σ`-additive set function, the value on a countable pairwise disjoint union in
`𝒜` is the sum of the values on its members. -/
theorem IsSigmaAdditive.eq_tsum {𝒜 : Set (Set Ω)} {μ : 𝒜 → ℝ≥0∞}
    (hμ : IsSigmaAdditive 𝒜 μ) (s : ℕ → 𝒜)
    (h_disjoint : Pairwise (fun i j ↦ Disjoint (s i).1 (s j).1))
    (h_union : (⋃ i, (s i).1) ∈ 𝒜) :
    μ ⟨⋃ i, (s i).1, h_union⟩ = ∑' i, μ (s i) :=
  hμ s h_disjoint h_union

/-- A set function on `𝒜` is finitely subadditive if its value on each member is bounded
above by the sum of the values on any finite cover by members of `𝒜`. -/
def IsFinitelySubadditive (𝒜 : Set (Set Ω)) (μ : 𝒜 → ℝ≥0∞) : Prop :=
  ∀ ⦃n : ℕ⦄ (s : 𝒜) (cover : Fin n → 𝒜),
    s.1 ⊆ ⋃ i, (cover i).1 → μ s ≤ ∑ i, μ (cover i)

/-- For a finitely subadditive set function, the sum of the values on any finite cover by
members of `𝒜` bounds the value on a covered member `s`. -/
theorem IsFinitelySubadditive.le_sum {𝒜 : Set (Set Ω)} {μ : 𝒜 → ℝ≥0∞}
    (hμ : IsFinitelySubadditive 𝒜 μ) ⦃n : ℕ⦄ (s : 𝒜) (cover : Fin n → 𝒜)
    (h_cover : s.1 ⊆ ⋃ i, (cover i).1) :
    μ s ≤ ∑ i, μ (cover i) :=
  hμ s cover h_cover

/-- A set function on `𝒜` is `σ`-subadditive if its value on each member is bounded above
by the sum of the values on any countable cover by members of `𝒜`. -/
def IsSigmaSubadditive (𝒜 : Set (Set Ω)) (μ : 𝒜 → ℝ≥0∞) : Prop :=
  ∀ (s : 𝒜) (cover : ℕ → 𝒜), s.1 ⊆ ⋃ i, (cover i).1 → μ s ≤ ∑' i, μ (cover i)

/-- For a `σ`-subadditive set function, the sum of the values on any countable cover by
members of `𝒜` bounds the value on a covered member `s`. -/
theorem IsSigmaSubadditive.le_tsum {𝒜 : Set (Set Ω)} {μ : 𝒜 → ℝ≥0∞}
    (hμ : IsSigmaSubadditive 𝒜 μ) (s : 𝒜) (cover : ℕ → 𝒜)
    (h_cover : s.1 ⊆ ⋃ i, (cover i).1) :
    μ s ≤ ∑' i, μ (cover i) :=
  hμ s cover h_cover

end MeasureTheory.SetFunction
