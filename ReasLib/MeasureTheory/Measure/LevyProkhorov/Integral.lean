/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral bounds from the Lévy–Prokhorov distance

For probability measures at Lévy–Prokhorov distance less than `δ`, the
expectation of a nonnegative `1`-Lipschitz test function bounded by `M`
under the first measure is at most its expectation under the second
plus `(M + 1) * δ`. The Lipschitz condition controls the thickening of
a superlevel set by shifting the function upward.
-/

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

noncomputable section

universe u

namespace ProbabilityTheory

section

variable {E : Type u} [MetricSpace E]

/-- The open `ε`-thickening of a superlevel set of a `1`-Lipschitz function
is contained in the same superlevel set of the function shifted by `ε`. -/
private lemma thickening_superlevel_subset_add_le
    {g : BoundedContinuousFunction E ℝ} (hLip : LipschitzWith 1 g) {ε t : ℝ} :
    Metric.thickening ε {x | t ≤ g x} ⊆ {x | t ≤ g x + ε} := by
  intro x hx
  rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
  -- Proof comment: a point within `ε` of a `t`-superlevel point stays in the `t`-superlevel of
  -- the shifted function because `g` is `1`-Lipschitz.
  have hdist_metric : dist (g y) (g x) ≤ dist y x := by
    simpa using hLip.dist_le_mul y x
  have hdist : |g y - g x| ≤ ε := by
    have : dist (g y) (g x) ≤ ε :=
      hdist_metric.trans <| le_of_lt (by simpa [dist_comm] using hxy)
    simpa [Real.dist_eq] using this
  have hsub : g y - g x ≤ ε := (abs_le.mp hdist).2
  have hy' : t ≤ g y := by simpa using hy
  have hgy : g y ≤ g x + ε := by linarith
  exact le_trans hy' hgy

end

variable {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]

/-- If a nonnegative `1`-Lipschitz bounded continuous function `g` has `‖g‖ ≤ M` and
the Lévy–Prokhorov distance from `P` to `Q` is less than `δ`, then its expectation under
`P` is at most its expectation under `Q` plus `(M + 1) * δ`. -/
public lemma integral_le_add_mul_of_levyProkhorovDist_lt
    {P Q : ProbabilityMeasure E} {g : BoundedContinuousFunction E ℝ} {M δ : ℝ}
    (hLip : LipschitzWith 1 g) (h_nonneg : ∀ x, 0 ≤ g x) (h_norm : ‖g‖ ≤ M)
    (hδ : levyProkhorovDist (P : Measure E) (Q : Measure E) < δ) :
    ∫ x, g x ∂(P : Measure E) ≤ ∫ x, g x ∂(Q : Measure E) + (M + 1) * δ := by
  have hLP_nonneg : 0 ≤ levyProkhorovDist (P : Measure E) (Q : Measure E) := by
    simp [MeasureTheory.levyProkhorovDist]
  have hδ_pos : 0 < δ := lt_of_le_of_lt hLP_nonneg hδ
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hLPEDist :
      levyProkhorovEDist (P : Measure E) (Q : Measure E) < ENNReal.ofReal δ := by
    refine (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top _ _) ENNReal.ofReal_ne_top).1 ?_
    simpa [MeasureTheory.levyProkhorovDist, ENNReal.toReal_ofReal hδ_nonneg] using hδ
  have hbase :=
    BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt
      (P : Measure E) (Q : Measure E) hδ_pos hLPEDist g (Filter.Eventually.of_forall h_nonneg)
  let gShift : BoundedContinuousFunction E ℝ := g + BoundedContinuousFunction.const E δ
  have hshift_nonneg : 0 ≤ᵐ[(Q : Measure E)] fun x ↦ gShift x := by
    exact Filter.Eventually.of_forall (fun x ↦ by
      change 0 ≤ g x + δ
      exact add_nonneg (h_nonneg x) hδ_nonneg)
  have hshift_upper : (fun x ↦ gShift x) ≤ᵐ[(Q : Measure E)] fun _ ↦ M + δ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have hx_le : g x ≤ ‖g‖ := BoundedContinuousFunction.apply_le_norm g x
    simp [gShift]
    linarith
  have hthick_int :
      IntegrableOn
        (fun t : ℝ ↦ (Q : Measure E).real (Metric.thickening δ {a | t ≤ g a}))
        (Set.Ioc 0 ‖g‖) := by
    apply Measure.integrableOn_of_bounded (M := (Q : Measure E).real Set.univ)
        measure_Ioc_lt_top.ne
    · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
      intro s t hst
      exact measure_mono <|
        Metric.thickening_subset_of_subset δ (fun _ h ↦ hst.trans h)
    · apply Filter.Eventually.of_forall fun t ↦ ?_
      simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.subset_univ _)
  have hshift_small_int :
      IntegrableOn (fun t : ℝ ↦ (Q : Measure E).real {a | t ≤ gShift a}) (Set.Ioc 0 ‖g‖) := by
    apply Measure.integrableOn_of_bounded (M := (Q : Measure E).real Set.univ)
        measure_Ioc_lt_top.ne
    · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
      intro s t hst
      exact measure_mono (fun _ h ↦ hst.trans h)
    · apply Filter.Eventually.of_forall fun t ↦ ?_
      simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.subset_univ _)
  have hshift_big_int :
      IntegrableOn (fun t : ℝ ↦ (Q : Measure E).real {a | t ≤ gShift a}) (Set.Ioc 0 (M + δ)) := by
    apply Measure.integrableOn_of_bounded (M := (Q : Measure E).real Set.univ)
        measure_Ioc_lt_top.ne
    · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
      intro s t hst
      exact measure_mono (fun _ h ↦ hst.trans h)
    · apply Filter.Eventually.of_forall fun t ↦ ?_
      simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.subset_univ _)
  have htail_le :
      ∫ t in Set.Ioc 0 ‖g‖, (Q : Measure E).real (Metric.thickening δ {a | t ≤ g a}) ≤
        ∫ t in Set.Ioc 0 ‖g‖, (Q : Measure E).real {a | t ≤ gShift a} := by
    refine setIntegral_mono_on hthick_int hshift_small_int measurableSet_Ioc ?_
    intro t ht
    exact measureReal_mono (thickening_superlevel_subset_add_le hLip)
  have h_end : ‖g‖ ≤ M + δ := by
    linarith
  have hshift_nonneg_set :
      0 ≤ᵐ[volume.restrict (Set.Ioc 0 (M + δ))]
        fun t : ℝ ↦ (Q : Measure E).real {a | t ≤ gShift a} := by
    exact Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg
  have htail_extend :
      ∫ t in Set.Ioc 0 ‖g‖, (Q : Measure E).real {a | t ≤ gShift a} ≤
        ∫ t in Set.Ioc 0 (M + δ), (Q : Measure E).real {a | t ≤ gShift a} := by
    refine setIntegral_mono_set hshift_big_int hshift_nonneg_set ?_
    exact Filter.Eventually.of_forall (Set.Ioc_subset_Ioc le_rfl h_end)
  have hlayer :
      ∫ t in Set.Ioc 0 (M + δ), (Q : Measure E).real {a | t ≤ gShift a} =
        ∫ x, gShift x ∂(Q : Measure E) := by
    symm
    exact (gShift.integrable (Q : Measure E)).integral_eq_integral_Ioc_meas_le
      hshift_nonneg hshift_upper
  have hshift_int :
      ∫ x, gShift x ∂(Q : Measure E) = ∫ x, g x ∂(Q : Measure E) + δ := by
    -- Proof comment: integrating a constant over a probability measure contributes exactly that
    -- constant.
    simpa [gShift, probReal_univ] using
      (g.integral_add_const (μ := (Q : Measure E)) δ)
  have hthick_bound :
      ∫ t in Set.Ioc 0 ‖g‖, (Q : Measure E).real (Metric.thickening δ {a | t ≤ g a}) ≤
        ∫ x, g x ∂(Q : Measure E) + δ := by
    exact htail_le.trans (htail_extend.trans <| hlayer.le.trans_eq hshift_int)
  have hmul : δ * ‖g‖ ≤ δ * M := mul_le_mul_of_nonneg_left h_norm hδ_nonneg
  -- Proof comment: the Prokhorov layer-cake estimate and the shifted upper cutoff together
  -- produce the linear `(M + 1) * δ` bound.
  calc
    ∫ x, g x ∂(P : Measure E)
      ≤ (∫ t in Set.Ioc 0 ‖g‖, (Q : Measure E).real (Metric.thickening δ {a | t ≤ g a})) +
          δ * ‖g‖ := hbase
    _ ≤ (∫ x, g x ∂(Q : Measure E) + δ) + δ * ‖g‖ := by
      gcongr
    _ ≤ (∫ x, g x ∂(Q : Measure E) + δ) + δ * M := by
      simpa [add_assoc] using add_le_add_left hmul (∫ x, g x ∂(Q : Measure E) + δ)
    _ = ∫ x, g x ∂(Q : Measure E) + (M + 1) * δ := by ring

end ProbabilityTheory
