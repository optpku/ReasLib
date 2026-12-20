/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.CDF
public import ReasLib.MeasureTheory.Measure.Exhaustion
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Measurable subsets of prescribed mass

For a measure on a standard Borel space that vanishes on singletons, a measurable
set of finite mass contains a measurable subset of any prescribed mass up to its
own. The proof normalizes the restricted measure and uses a distribution-function
cut after embedding the space into the unit interval.

If the measure is σ-finite with infinite total mass, choosing exact cuts in
disjoint finite-mass sets gives countably many disjoint measurable sets of mass `1`.
-/

public section

open Set
open scoped ENNReal NNReal unitInterval

namespace MeasureTheory

universe u

variable {E : Type u} [MeasurableSpace E]
variable (μ : Measure E) {A : Set E}

/-- Normalizing `μ.restrict A` rewrites its mass at any set `B` as
`μ (A ∩ B) / μ A` when `A` is measurable with nonzero finite mass. -/
private lemma normalize_restrict_apply_eq_div
    [Nonempty E] (hA : MeasurableSet A) (hA0 : μ A ≠ 0) (hA_top : μ A ≠ ⊤) {B : Set E} :
    let νA : FiniteMeasure E := by
      have hfin : IsFiniteMeasure (μ.restrict A) := by
        refine IsFiniteMeasure.mk ?_
        simpa [Measure.restrict_apply_univ, hA] using hA_top.lt_top
      exact ⟨μ.restrict A, hfin⟩
    (νA.normalize.toFiniteMeasure B : ℝ≥0∞) = μ (A ∩ B) / μ A := by
  let νA : FiniteMeasure E := by
    have hfin : IsFiniteMeasure (μ.restrict A) := by
      refine IsFiniteMeasure.mk ?_
      simpa [Measure.restrict_apply_univ, hA] using hA_top.lt_top
    exact ⟨μ.restrict A, hfin⟩
  have hνA0 : νA ≠ 0 := by
    intro hzero
    apply hA0
    -- A zero finite restriction would have zero total mass.
    have hzero_univ : ((νA : Measure E) Set.univ) = 0 := by
      simpa using congrArg (fun ν : FiniteMeasure E ↦ ((ν : Measure E) Set.univ)) hzero
    simpa [νA, Measure.restrict_apply_univ, hA] using hzero_univ
  change (νA.normalize.toFiniteMeasure B : ℝ≥0∞) = μ (A ∩ B) / μ A
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change (νA.normalize : Measure E) B = μ (A ∩ B) / μ A
  have hmass0 : νA.mass ≠ 0 := (FiniteMeasure.mass_nonzero_iff νA).2 hνA0
  have hmass : (↑νA.mass : ℝ≥0∞) = μ A := by
    rw [FiniteMeasure.ennreal_mass (μ := νA)]
    change μ.restrict A Set.univ = μ A
    exact Measure.restrict_apply_univ (μ := μ) A
  rw [νA.toMeasure_normalize_eq_of_nonzero hνA0, Measure.coe_nnreal_smul_apply,
    ENNReal.coe_inv hmass0, hmass, ENNReal.div_eq_inv_mul]
  congr 1
  simpa [νA, Set.inter_comm] using Measure.restrict_apply' (μ := μ) hA (t := B)

variable [StandardBorelSpace E] [NullSingletonClass μ]

/-- For a measure that vanishes on singletons on a standard Borel space, a measurable set
of finite mass contains a measurable subset of any prescribed mass up to and including its own. -/
lemma exists_measurable_subset_measure_eq_of_ne_top
    (hA : MeasurableSet A) (hA_top : μ A ≠ ⊤) {r : ENNReal} (hr : r ≤ μ A) :
    ∃ B ⊆ A, MeasurableSet B ∧ μ B = r := by
  by_cases hA0 : μ A = 0
  · -- When `μ A = 0`, every admissible target mass is already `0`.
    have hr0 : r = 0 := by
      exact le_antisymm (by simpa [hA0] using hr) bot_le
    refine ⟨∅, Set.empty_subset A, MeasurableSet.empty, ?_⟩
    simp [hr0]
  · have hA_nonempty : A.Nonempty := nonempty_of_measure_ne_zero hA0
    obtain ⟨a, _⟩ := hA_nonempty
    have hE : Nonempty E := ⟨a⟩
    let νA : FiniteMeasure E := by
      have hfin : IsFiniteMeasure (μ.restrict A) := by
        refine IsFiniteMeasure.mk ?_
        simpa [Measure.restrict_apply_univ, hA] using hA_top.lt_top
      exact ⟨μ.restrict A, hfin⟩
    let g : E → I := unitInterval.sigmoid ∘ embeddingReal E
    have hg : MeasurableEmbedding g := measurableEmbedding_sigmoid_comp_embeddingReal E
    let ν : ProbabilityMeasure E := @FiniteMeasure.normalize E hE _ νA
    have hνA0 : νA ≠ 0 := by
      intro hzero
      apply hA0
      have hzero_univ := congrArg (fun η : FiniteMeasure E ↦ (η : Measure E) Set.univ) hzero
      simpa [νA, Measure.restrict_apply_univ] using hzero_univ
    have hnorm : NullSingletonClass (ν : Measure E) := by
      change NullSingletonClass (↑(@FiniteMeasure.normalize E hE _ νA) : Measure E)
      rw [@FiniteMeasure.toMeasure_normalize_eq_of_nonzero E hE _ νA hνA0]
      refine ⟨fun x ↦ ?_⟩
      change ((νA.mass⁻¹ : ℝ≥0) • μ.restrict A) {x} = 0
      rw [Measure.coe_nnreal_smul_apply, measure_singleton, mul_zero]
    let ρ : Measure I := (ν : Measure E).map g
    have hr_top : r ≠ ⊤ := (lt_of_le_of_lt hr hA_top.lt_top).ne
    have hdiv_top : r / μ A ≠ ⊤ := ENNReal.div_ne_top hr_top hA0
    have hdiv_le_one : r / μ A ≤ 1 := by
      rw [ENNReal.div_le_iff hA0 hA_top]
      simpa using hr
    have hratio_nonneg : 0 ≤ (r / μ A).toReal := ENNReal.toReal_nonneg
    have hratio_le_one : (r / μ A).toReal ≤ 1 := by
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hdiv_le_one)
    have hρ : NullSingletonClass ρ :=
      @MeasurableEmbedding.nullSingletonClass_map E I _ _ g hg (ν : Measure E) hnorm
    obtain ⟨x, hx⟩ :=
      @ProbabilityTheory.unitInterval.exists_measure_Icc_eq ρ hρ
        (Measure.isProbabilityMeasure_map hg.measurable.aemeasurable) _ hratio_nonneg hratio_le_one
    let B : Set E := A ∩ g ⁻¹' Set.Icc 0 x
    have hpre : MeasurableSet (g ⁻¹' Set.Icc 0 x) := hg.measurable measurableSet_Icc
    have hB_meas : MeasurableSet B := hA.inter hpre
    have hB_subset : B ⊆ A := Set.inter_subset_left
    have hmap_cut : μ B / μ A = r / μ A := by
      -- The chosen initial segment has exactly the target normalized mass, and the
      -- bridge lemma rewrites that normalized mass back in terms of `μ`.
      calc
        μ B / μ A = (ν.toFiniteMeasure (g ⁻¹' Set.Icc 0 x) : ℝ≥0∞) := by
          exact (@normalize_restrict_apply_eq_div E _ μ A hE hA hA0 hA_top
            (g ⁻¹' Set.Icc 0 x)).symm
        _ = ρ (Set.Icc 0 x) := by
          rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
          exact (hg.map_apply (ν : Measure E) (Set.Icc 0 x)).symm
        _ = ENNReal.ofReal ((r / μ A).toReal) := hx
        _ = r / μ A := by rw [ENNReal.ofReal_toReal hdiv_top]
    have hB_mass : μ B = r := by
      -- Cancel the common nonzero finite factor `μ A` from the normalized identity.
      have hmul := congrArg (fun z : ENNReal ↦ μ A * z) hmap_cut
      simpa only [ENNReal.mul_div_cancel hA0 hA_top] using hmul
    exact ⟨B, hB_subset, hB_meas, hB_mass⟩

/-- An infinite sigma-finite measure that vanishes on singletons on a standard Borel space
admits countably many pairwise disjoint measurable sets of mass exactly `1`. -/
lemma exists_pairwiseDisjoint_measure_eq_one_of_sigmaFinite
    [SigmaFinite μ] (hμ_top : μ Set.univ = ⊤) :
    ∃ s : ℕ → Set E, Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧ (∀ n, MeasurableSet (s n)) ∧
      (∀ n, μ (s n) = 1) := by
  obtain ⟨t, ht_disj, ht_meas, ht_large, ht_finite⟩ :=
    exists_pairwiseDisjoint_large_finite_blocks_of_sigmaFinite (μ := μ) (c := 1)
      zero_lt_one (by simp) hμ_top
  choose s hs_subset hs_meas hs_mass using fun n ↦
    exists_measurable_subset_measure_eq_of_ne_top (μ := μ) (A := t n) (ht_meas n)
      (ht_finite n).ne (show (1 : ENNReal) ≤ μ (t n) from ht_large n)
  refine ⟨s, ?_, hs_meas, hs_mass⟩
  intro i j hij
  exact (ht_disj hij).mono (hs_subset i) (hs_subset j)

end MeasureTheory
