/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import ReasLib.MeasureTheory.MeasurableSpace.Generate

/-!
# Dirac measures and weighted atomic measures

If the supporting singleton is measurable, a Dirac measure evaluates every set
by membership of its point, and its completion makes every set measurable. For
the trivial σ-algebra, all Dirac measures coincide and the completion gives the
same σ-algebra.

A sum of weighted Dirac measures on `ℝ` is locally finite exactly when the
weights of the atoms in each bounded interval are summable. Summability of all
the weights gives finite total mass.
-/

set_option backward.isDefEq.respectTransparency false

public section

open Set

namespace MeasureTheory

universe u

variable {Ω : Type u} [m : MeasurableSpace Ω]

namespace Measure

/-- If the singleton `{ω}` is measurable, the Dirac measure at `ω` evaluates any set `s`
as the indicator of membership of `ω` in `s`. -/
theorem dirac_apply_of_measurableSet_singleton (ω : Ω)
    (hω : MeasurableSet ({ω} : Set Ω)) (s : Set Ω) :
    dirac ω s = s.indicator 1 ω := by
  by_cases h : ω ∈ s
  · rw [dirac_apply_of_mem h, indicator_of_mem h, Pi.one_apply]
  · rw [indicator_of_notMem h]
    have hsub : s ⊆ ({ω}ᶜ : Set Ω) :=
      subset_compl_comm.1 (singleton_subset_iff.2 h)
    exact measure_mono_null hsub (by simp [dirac_apply' ω hω.compl])

/-- On the trivial σ-algebra, a set has Dirac measure zero exactly when it is empty. -/
theorem dirac_apply_eq_zero_iff_of_bot (ω : Ω) (hΩ : m = ⊥) {s : Set Ω} :
    dirac ω s = 0 ↔ s = ∅ := by
  constructor
  · intro hs
    obtain ⟨t, hst, ht, hnull⟩ :=
      exists_measurable_superset_iff_measure_eq_zero.mpr hs
    have htBot : MeasurableSet[⊥] t := by
      rw [← hΩ]
      exact ht
    rcases MeasurableSpace.measurableSet_bot_iff.mp htBot with rfl | rfl
    · exact subset_empty_iff.mp hst
    · simp at hnull
  · rintro rfl
    exact measure_empty

/-- If the singleton `{ω}` is measurable, the completion of the Dirac measure at `ω`
is the Dirac measure at the same point on the completed measurable space. -/
theorem completion_dirac_of_measurableSet_singleton (ω : Ω)
    (hω : MeasurableSet ({ω} : Set Ω)) :
    (dirac ω).completion = (dirac ω : Measure (NullMeasurableSpace Ω (dirac ω))) := by
  apply Measure.ext
  intro s hs
  rw [completion_apply, dirac_apply_of_measurableSet_singleton ω hω (s : Set Ω)]
  have hright := @dirac_apply' (NullMeasurableSpace Ω (dirac ω)) inferInstance s ω hs
  exact hright.symm

end Measure

/-- If the singleton `{ω}` is measurable, every set is null measurable for the Dirac measure
at `ω`, so every set is measurable in its completion. -/
theorem nullMeasurableSet_dirac_of_measurableSet_singleton (ω : Ω)
    (hω : MeasurableSet ({ω} : Set Ω)) (s : Set Ω) :
    NullMeasurableSet s (Measure.dirac ω) := by
  by_cases h : ω ∈ s
  · -- The complement misses the Dirac point and thus has measure zero.
    apply NullMeasurableSet.of_compl
    apply NullMeasurableSet.of_null
    rw [Measure.dirac_apply_of_measurableSet_singleton ω hω sᶜ]
    have hcompl : ω ∉ sᶜ := by simpa using h
    simp [hcompl]
  · apply NullMeasurableSet.of_null
    rw [Measure.dirac_apply_of_measurableSet_singleton ω hω s]
    simp [h]

/-- On the trivial σ-algebra, the null-measurable sets for a Dirac measure are exactly the
measurable sets, so the completion adds no measurable sets. -/
theorem nullMeasurableSet_dirac_iff_of_bot (ω : Ω) (hΩ : m = ⊥) (s : Set Ω) :
    NullMeasurableSet s (Measure.dirac ω) ↔ MeasurableSet s := by
  have hcomplete : (Measure.dirac ω).IsComplete := by
    refine Measure.isComplete_iff.mpr fun t ht => ?_
    rw [(Measure.dirac_apply_eq_zero_iff_of_bot ω hΩ).mp ht]
    exact MeasurableSet.empty
  exact ⟨fun hs => @NullMeasurableSet.measurable_of_complete Ω m (Measure.dirac ω) s hs hcomplete,
    MeasurableSet.nullMeasurableSet⟩

namespace Measure

/-- On the trivial σ-algebra, the completion of the Dirac measure at `ω`
is the Dirac measure at the same point on the completed measurable space. -/
theorem completion_dirac_of_bot (ω : Ω) (hΩ : m = ⊥) :
    (dirac ω).completion = (dirac ω : Measure (NullMeasurableSpace Ω (dirac ω))) := by
  apply Measure.ext
  intro s hs
  have hs' : MeasurableSet[m] (s : Set Ω) :=
    (nullMeasurableSet_dirac_iff_of_bot ω hΩ (s : Set Ω)).mp hs
  rw [completion_apply, dirac_apply' ω hs']
  have hright := @dirac_apply' (NullMeasurableSpace Ω (dirac ω)) inferInstance s ω hs
  exact hright.symm

/-- On the trivial σ-algebra, the Dirac measures at any two points are equal because the
only measurable sets are the empty set and the entire space. -/
theorem dirac_eq_dirac_of_bot (ω₁ ω₂ : Ω) (hΩ : m = ⊥) :
    (dirac ω₁ : Measure Ω) = dirac ω₂ := by
  apply dirac_eq_dirac_iff_forall_mem_iff_mem.mpr
  intro s hs
  have hsBot : MeasurableSet[⊥] s := by
    rw [← hΩ]
    exact hs
  rcases MeasurableSpace.measurableSet_bot_iff.mp hsBot with rfl | rfl <;> simp

/-- The Dirac measure at `ω₀` is complete on the σ-algebra generated by the singletons
away from `ω₀`. -/
instance dirac_isComplete_generateFrom_singletonsAwayFrom (ω₀ : Ω) :
    (@dirac Ω (MeasurableSpace.generateFrom (MeasurableSpace.singletonsAwayFrom ω₀)) ω₀).IsComplete := by
  rw [Measure.isComplete_iff]
  intro s hs_null
  -- A measurable null superset misses the Dirac point and therefore is countable.
  obtain ⟨t, hst, ht_meas, ht_null⟩ :=
    @exists_measurable_superset_of_null Ω
      (MeasurableSpace.generateFrom (MeasurableSpace.singletonsAwayFrom ω₀)) _ s hs_null
  have hω₀_not_mem_t : ω₀ ∉ t := by
    intro hmem
    exact one_ne_zero
      ((@dirac_apply_of_mem Ω
        (MeasurableSpace.generateFrom (MeasurableSpace.singletonsAwayFrom ω₀)) t ω₀
        hmem).symm.trans ht_null)
  have ht_countable : t.Countable := by
    rcases (MeasurableSpace.measurableSet_generateFrom_singletonsAwayFrom_iff ω₀).1 ht_meas with
      ht_countable | ht_cocountable
    · exact ht_countable.1
    · exact (hω₀_not_mem_t ht_cocountable.1).elim
  -- Subsets of a countable set missing the point have the same two properties.
  exact (MeasurableSpace.measurableSet_generateFrom_singletonsAwayFrom_iff ω₀).2
    (Or.inl ⟨ht_countable.mono hst, fun hmem ↦ hω₀_not_mem_t (hst hmem)⟩)

end Measure

end MeasureTheory

open scoped ENNReal

noncomputable section

namespace MeasureTheory.Measure

/-- The weighted atomic measure attached to the atoms `x n` and
weights `α n`. -/
private def weightedAtomicMeasure (x : ℕ → ℝ) (α : ℕ → NNReal) : Measure ℝ :=
  Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))

/-- The mass of a closed interval under the weighted atomic measure is
the corresponding weighted indicator sum. -/
private theorem weightedAtomicMeasure_Icc_eq_tsum_indicator
    (x : ℕ → ℝ) (α : ℕ → NNReal) (a b : ℝ) :
    weightedAtomicMeasure x α (Set.Icc a b) =
      ∑' n, if x n ∈ Set.Icc a b then (α n : ℝ≥0∞) else 0 := by
  -- Expand the sum measure and evaluate each weighted Dirac mass on the interval.
  rw [weightedAtomicMeasure, Measure.sum_apply _ measurableSet_Icc]
  refine tsum_congr fun n ↦ ?_
  by_cases hmem : x n ∈ Set.Icc a b <;> simp [Measure.smul_apply, hmem]

/-- Bounded summability of the weights forces finite mass on every
symmetric closed interval `[-K, K]`. -/
private theorem weightedAtomicMeasure_symmetricIcc_ltTop_of_boundedWeightSummable
    (x : ℕ → ℝ) (α : ℕ → NNReal)
    (hloc : ∀ K : ℝ, 0 < K → Summable (fun n ↦ if |x n| ≤ K then α n else 0))
    {K : ℝ} (hK : 0 < K) :
    weightedAtomicMeasure x α (Set.Icc (-K) K) < ∞ := by
  -- Rewrite the interval mass as a series and appeal to the given bounded summability hypothesis.
  rw [weightedAtomicMeasure_Icc_eq_tsum_indicator x α (-K) K]
  have hsummable : Summable (fun n ↦ if x n ∈ Set.Icc (-K) K then α n else 0) := by
    simpa [Set.mem_Icc, abs_le] using hloc K hK
  have htsum :
      (∑' n, (((if x n ∈ Set.Icc (-K) K then α n else 0 : NNReal) : ℝ≥0∞))) =
        ∑' n, if x n ∈ Set.Icc (-K) K then (α n : ℝ≥0∞) else 0 := by
    refine tsum_congr fun n ↦ ?_
    by_cases hmem : x n ∈ Set.Icc (-K) K <;> simp [hmem]
  exact lt_top_iff_ne_top.mpr <|
    by
      rw [← htsum]
      exact
        (show
          (∑' n, ((if x n ∈ Set.Icc (-K) K then α n else 0 : NNReal) : ℝ≥0∞)) ≠ ∞ from
            ENNReal.tsum_coe_ne_top_iff_summable.mpr hsummable)

/-- Bounded summability of the weights forces finite mass on every
bounded closed interval. -/
private theorem weightedAtomicMeasure_Icc_ltTop_of_boundedWeightSummable
    (x : ℕ → ℝ) (α : ℕ → NNReal)
    (hloc : ∀ K : ℝ, 0 < K → Summable (fun n ↦ if |x n| ≤ K then α n else 0))
    {a b : ℝ} :
    weightedAtomicMeasure x α (Set.Icc a b) < ∞ := by
  let K : ℝ := max |a| |b| + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hsubset : Set.Icc a b ⊆ Set.Icc (-K) K := by
    intro y hy
    have habs : |y| ≤ max |a| |b| := abs_le_max_abs_abs hy.1 hy.2
    have hKy : |y| ≤ K := by
      dsimp [K]
      linarith
    exact abs_le.mp hKy
  -- Compare the bounded interval to a slightly larger symmetric interval.
  exact lt_of_le_of_lt (measure_mono hsubset)
    (weightedAtomicMeasure_symmetricIcc_ltTop_of_boundedWeightSummable x α hloc hK)

-- Proof sketch: local finiteness of the weighted atomic measure is exactly finite mass on bounded
-- neighborhoods, and the interval-mass formula turns this into bounded summability of the weights.
/-- The weighted atomic measure `∑' n, α n δ_(x n)` on `ℝ` is locally finite exactly when the
total weight of the atoms in every bounded interval `[-K, K]` is finite. -/
theorem isLocallyFiniteMeasure_sum_smul_dirac_iff
    (x : ℕ → ℝ) (α : ℕ → NNReal) :
    IsLocallyFiniteMeasure
        (Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))) ↔
      ∀ K : ℝ, 0 < K → Summable (fun n ↦ if |x n| ≤ K then α n else 0) := by
  simpa [weightedAtomicMeasure] using
    (show IsLocallyFiniteMeasure (weightedAtomicMeasure x α) ↔
        ∀ K : ℝ, 0 < K → Summable (fun n ↦ if |x n| ≤ K then α n else 0) from by
      constructor
      · intro hμ K hK
        have hfinite : weightedAtomicMeasure x α (Set.Icc (-K) K) < ∞ :=
          @measure_Icc_lt_top ℝ _ _ _ _ _ hμ _ _
        rw [weightedAtomicMeasure_Icc_eq_tsum_indicator x α (-K) K] at hfinite
        have htsum :
            (∑' n, (((if x n ∈ Set.Icc (-K) K then α n else 0 : NNReal) : ℝ≥0∞))) =
              ∑' n, if x n ∈ Set.Icc (-K) K then (α n : ℝ≥0∞) else 0 := by
          refine tsum_congr fun n ↦ ?_
          by_cases hmem : x n ∈ Set.Icc (-K) K <;> simp [hmem]
        have hsummable :
            Summable (fun n ↦ if x n ∈ Set.Icc (-K) K then α n else 0) := by
          exact ENNReal.tsum_coe_ne_top_iff_summable.mp <|
            (show
              (∑' n, ((if x n ∈ Set.Icc (-K) K then α n else 0 : NNReal) : ℝ≥0∞)) ≠ ∞ from
                by rw [htsum]; simpa using (lt_top_iff_ne_top.mp hfinite))
        simpa [Set.mem_Icc, abs_le] using hsummable
      · intro hloc
        refine ⟨fun t ↦ ?_⟩
        refine ⟨Set.Icc (t - 1) (t + 1), ?_, ?_⟩
        · exact Icc_mem_nhds (by linarith) (by linarith)
        · exact weightedAtomicMeasure_Icc_ltTop_of_boundedWeightSummable x α hloc)

/-- The sum of Dirac measures with summable nonnegative weights has finite total mass. -/
theorem isFiniteMeasure_sum_smul_dirac (x : ℕ → ℝ) (α : ℕ → NNReal)
    (hα : Summable α) :
    IsFiniteMeasure (Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))) := by
  refine ⟨?_⟩
  -- Compute the total mass on `univ` by summing the weights.
  have hmass :
      (Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))) Set.univ =
        ∑' n, (α n : ℝ≥0∞) := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_congr fun n ↦ ?_
    simp [Measure.smul_apply]
  rw [hmass]
  exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr hα)

/-- A weighted sum of Dirac measures is finite when summability of its weights is available
as a fact. -/
instance isFiniteMeasure_sum_smul_dirac_of_fact (x : ℕ → ℝ) (α : ℕ → NNReal)
    [hα : Fact (Summable α)] :
    IsFiniteMeasure (Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))) :=
  isFiniteMeasure_sum_smul_dirac x α hα.out

end MeasureTheory.Measure
