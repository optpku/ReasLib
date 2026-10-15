module


public import ReasLib.MeasureTheory.Lebesgue

@[expose] public section

/- Definition 7.1 (Measurable sets and Lebesgue measure axioms): for `n ∈ ℕ`, a collection
`M ⊆ 𝒫(ℝ^n)` and a function `m : M → [0, +∞]` (modeled here as
`m : Set (Fin n → ℝ) → ENNReal`) satisfy the following axioms. -/
#check (MeasureTheory.Lebesgue.IsLebesgueMeasureAxioms :
  (n : ℕ) → Set (Set (Fin n → ℝ)) → (Set (Fin n → ℝ) → ENNReal) → Prop)

/- Theorem 7.1 (Existence of Lebesgue measure): for each dimension `n`, there exist a
`σ`-algebra `M ⊆ 𝒫(ℝ^n)` and a function `m : M → [0,+∞]` (modeled as
`m : Set (Fin n → ℝ) → ENNReal`) satisfying the Borel property, complementarity,
closure under countable unions and intersections, `m(∅) = 0`, positivity,
countable additivity on pairwise disjoint families, normalization `m([0,1]^n) = 1`,
and translation invariance. -/
#check (MeasureTheory.Lebesgue.exists_lebesgue_measure_axioms :
  (n : ℕ) → ∃ (M : Set (Set (Fin n → ℝ))) (m : Set (Fin n → ℝ) → ENNReal),
    MeasureTheory.Lebesgue.IsLebesgueMeasureAxioms n M m)
