/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Data.Int.LatticePoint

/-!
# Infinite clusters and the percolation probability

The probability that the origin belongs to an infinite open cluster is
bounded by the probability that an infinite open cluster exists anywhere.
When the infinite-cluster marginals are translation invariant, a zero
probability at the origin gives zero probability at each site and hence
zero probability for their countable union. If the global probability
satisfies a zero–one law, positive probability at the origin forces the
global probability to be one.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 2.
-/

@[expose] public section

universe u

open MeasureTheory

variable {Ω : Type u} [MeasurableSpace Ω] {d : ℕ}

/-- The event that some open cluster in `ℤ^d` is infinite. -/
def percolationOccurs (cluster : LatticePoint d → Ω → Set (LatticePoint d)) : Set Ω :=
  {ω | ∃ x : LatticePoint d, Set.Infinite (cluster x ω)}

/-- The probability under `μ` that some open cluster is infinite. -/
noncomputable def percolationProbability (μ : ProbabilityMeasure Ω)
    (cluster : LatticePoint d → Ω → Set (LatticePoint d)) : NNReal :=
  μ (percolationOccurs cluster)

/-- The event that the open cluster containing the origin in `ℤ^d` is infinite. -/
def originInInfiniteClusterEvent (cluster : LatticePoint d → Ω → Set (LatticePoint d)) : Set Ω :=
  {ω | Set.Infinite (cluster 0 ω)}

/-- The probability under `μ` that the origin belongs to an infinite open cluster. -/
noncomputable def originPercolationProbability (μ : ProbabilityMeasure Ω)
    (cluster : LatticePoint d → Ω → Set (LatticePoint d)) : NNReal :=
  μ (originInInfiniteClusterEvent cluster)

/-- Translation invariance of the infinite-cluster marginals: the probability that a given site
belongs to an infinite open cluster does not depend on the site. -/
class HasTranslationInvariantInfiniteClusterMarginals
    (μ : ProbabilityMeasure Ω) (cluster : LatticePoint d → Ω → Set (LatticePoint d)) : Prop where
  /-- Every site has the same infinite-cluster marginal as the origin. -/
  site_eq_origin :
    ∀ y : LatticePoint d,
      μ {ω | Set.Infinite (cluster y ω)} = originPercolationProbability μ cluster

/-- If the cluster family is constant in the site, its infinite-cluster marginal is the
same at every site. -/
instance HasTranslationInvariantInfiniteClusterMarginals.const
    (μ : ProbabilityMeasure Ω) (s : Ω → Set (LatticePoint d)) :
    HasTranslationInvariantInfiniteClusterMarginals μ (fun _ => s) where
  site_eq_origin := by
    intro y
    rfl

/-- Translation invariance of the infinite-cluster marginals means exactly that each site has the
same infinite-cluster marginal as the origin. -/
theorem hasTranslationInvariantInfiniteClusterMarginals_iff
    (μ : ProbabilityMeasure Ω) (cluster : LatticePoint d → Ω → Set (LatticePoint d)) :
    HasTranslationInvariantInfiniteClusterMarginals μ cluster ↔
      ∀ y : LatticePoint d,
        μ {ω | Set.Infinite (cluster y ω)} = originPercolationProbability μ cluster := by
  constructor
  · intro h_translation
    exact h_translation.site_eq_origin
  · intro h_translation
    exact ⟨h_translation⟩

/-- The percolation probability is the probability of the event that some open cluster is
infinite. -/
theorem percolationProbability_eq_probability_of_percolationOccurs
    (μ : ProbabilityMeasure Ω) (cluster : LatticePoint d → Ω → Set (LatticePoint d)) :
    percolationProbability μ cluster =
      μ {ω | ∃ x : LatticePoint d, Set.Infinite (cluster x ω)} := rfl

/-- Under translation invariance, the probability that the origin lies in an infinite open cluster
agrees with the corresponding probability at any lattice site. -/
theorem originPercolationProbability_eq_site
    (μ : ProbabilityMeasure Ω) (cluster : LatticePoint d → Ω → Set (LatticePoint d))
    [HasTranslationInvariantInfiniteClusterMarginals μ cluster]
    (y : LatticePoint d) :
    originPercolationProbability μ cluster = μ {ω | Set.Infinite (cluster y ω)} := by
  exact (HasTranslationInvariantInfiniteClusterMarginals.site_eq_origin y).symm

omit [MeasurableSpace Ω] in
/-- The event that the origin lies in an infinite open cluster is contained in the event that
percolation occurs somewhere in the lattice. -/
theorem originInInfiniteClusterEvent_subset_percolationOccurs
    (cluster : LatticePoint d → Ω → Set (LatticePoint d)) :
    originInInfiniteClusterEvent cluster ⊆ percolationOccurs cluster := by
  intro ω hω
  exact ⟨0, by simpa [originInInfiniteClusterEvent] using hω⟩

/-- The origin-percolation probability is bounded above by the percolation probability. -/
theorem originPercolationProbability_le_percolationProbability
    (μ : ProbabilityMeasure Ω) (cluster : LatticePoint d → Ω → Set (LatticePoint d)) :
    originPercolationProbability μ cluster ≤ percolationProbability μ cluster := by
  exact μ.apply_mono (originInInfiniteClusterEvent_subset_percolationOccurs cluster)

/-- If the origin-percolation probability vanishes and the infinite-cluster marginals are
translation invariant, then the percolation probability also vanishes. -/
theorem percolationProbability_eq_zero_of_originPercolationProbability_eq_zero
    (μ : ProbabilityMeasure Ω) (cluster : LatticePoint d → Ω → Set (LatticePoint d))
    [HasTranslationInvariantInfiniteClusterMarginals μ cluster]
    (h_origin : originPercolationProbability μ cluster = 0) :
    percolationProbability μ cluster = 0 := by
  have h_site_zero :
      ∀ y : LatticePoint d, (μ : Measure Ω) {ω | Set.Infinite (cluster y ω)} = 0 := by
    intro y
    apply (μ.null_iff_toMeasure_null _).1
    rw [← originPercolationProbability_eq_site μ cluster y]
    exact h_origin
  have h_union :
      percolationOccurs cluster = ⋃ y : LatticePoint d, {ω | Set.Infinite (cluster y ω)} := by
    ext ω
    simp [percolationOccurs]
  apply (μ.null_iff_toMeasure_null (percolationOccurs cluster)).2
  rw [h_union]
  exact measure_iUnion_null h_site_zero

/-- Under translation invariance of the infinite-cluster marginals and the assumed zero-or-one
dichotomy for the percolation probability, that probability vanishes when the origin-percolation
probability vanishes, and equals `1` when the origin-percolation probability is strictly positive. -/
theorem percolationProbability_zero_or_one_of_originPercolationProbability
    (μ : ProbabilityMeasure Ω) (cluster : LatticePoint d → Ω → Set (LatticePoint d))
    [HasTranslationInvariantInfiniteClusterMarginals μ cluster]
    (h_zero_or_one :
      percolationProbability μ cluster = 0 ∨ percolationProbability μ cluster = 1) :
    (originPercolationProbability μ cluster = 0 →
        percolationProbability μ cluster = 0) ∧
      (0 < originPercolationProbability μ cluster →
        percolationProbability μ cluster = 1) := by
  constructor
  · -- The vanishing branch is exactly the previously established zero-transfer lemma.
    intro h_origin_zero
    exact percolationProbability_eq_zero_of_originPercolationProbability_eq_zero
      μ cluster h_origin_zero
  · -- Positive origin-percolation forces positive percolation via the monotonicity comparison.
    intro h_origin_pos
    have h_perc_pos : 0 < percolationProbability μ cluster := by
      exact lt_of_lt_of_le h_origin_pos
        (originPercolationProbability_le_percolationProbability μ cluster)
    -- The assumed `0 ∨ 1` dichotomy leaves only the value `1`.
    cases h_zero_or_one with
    | inl h_perc_zero =>
        exact False.elim ((ne_of_gt h_perc_pos) h_perc_zero)
    | inr h_perc_one =>
        exact h_perc_one
