/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.LogNormal
public import ReasLib.Probability.Moments.Determinacy

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment indeterminacy of the standard log-normal law

Multiplying the standard log-normal density by `1 + sin (2π log x)` on
the positive half-line gives a probability law with the same moments.
The sine term is strictly positive on a fixed interval, giving that
interval strictly more mass and distinguishing the two laws. Thus the
standard log-normal law is not determined by its moments.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- The parameter-`1` perturbation density is pointwise bounded by
twice the standard log-normal density. -/
private lemma logNormalPerturbationPDFReal_one_nonneg_le_two_mul (x : ℝ) :
    0 ≤ logNormalPerturbationPDFReal ⟨1, by simp⟩ x ∧
      logNormalPerturbationPDFReal ⟨1, by simp⟩ x ≤
        2 * standardLogNormalPDFReal x := by
  refine ⟨logNormalPerturbationPDFReal_nonneg _ x, ?_⟩
  change standardLogNormalPDFReal x * (1 + 1 * Real.sin (2 * Real.pi * Real.log x)) ≤
    2 * standardLogNormalPDFReal x
  rw [one_mul]
  calc
    _ ≤ standardLogNormalPDFReal x * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (Real.sin_le_one _))
        (standardLogNormalPDFReal_nonneg x)
    _ = 2 * standardLogNormalPDFReal x := by ring

/-- On the interval
`[exp (1 / 6), exp (1 / 3)]`, the oscillatory log-normal correction is strictly positive. -/
private lemma standardLogNormalOscillationPosOnWitnessInterval
    {x : ℝ}
    (hx : x ∈ Set.Icc (Real.exp (1 / 6 : ℝ)) (Real.exp (1 / 3 : ℝ))) :
    0 < standardLogNormalPDFReal x * Real.sin (2 * Real.pi * Real.log x) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos (1 / 6 : ℝ)) hx.1
  have hlogLower : (1 / 6 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx.1
  have hlogUpper : Real.log x ≤ (1 / 3 : ℝ) := by
    rw [Real.log_le_iff_le_exp hxpos]
    exact hx.2
  have hsinPos : 0 < Real.sin (2 * Real.pi * Real.log x) := by
    apply Real.sin_pos_of_mem_Ioo
    constructor
    · nlinarith [Real.pi_pos, hlogLower]
    · nlinarith [Real.pi_pos, hlogUpper]
  have hdensityPos : 0 < standardLogNormalPDFReal x := by
    rw [standardLogNormalPDFReal, ite_eq_left hxpos]
    exact div_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 (Real.log x) one_ne_zero) hxpos
  -- Proof comment: both the base log-normal density and the sine factor are strictly positive on
  -- this witness interval, so their product is strictly positive as well.
  exact mul_pos hdensityPos hsinPos

/-- The witness interval carries strictly more mass under the parameter
`1` perturbation than under the standard log-normal law. -/
private lemma logNormalPerturbationMeasure_witnessInterval_gt_standard :
    standardLogNormal (Set.Icc (Real.exp (1 / 6 : ℝ)) (Real.exp (1 / 3 : ℝ))) <
      logNormalPerturbationMeasure ⟨1, by simp⟩
        (Set.Icc (Real.exp (1 / 6 : ℝ)) (Real.exp (1 / 3 : ℝ))) := by
  let s : Set ℝ := Set.Icc (Real.exp (1 / 6 : ℝ)) (Real.exp (1 / 3 : ℝ))
  have hs : MeasurableSet s := measurableSet_Icc
  have hvol : volume s ≠ 0 := by
    have hs_pos : 0 < volume s := by
      have hexp_lt : Real.exp (1 / 6 : ℝ) < Real.exp (1 / 3 : ℝ) := by
        exact Real.exp_lt_exp.mpr (by norm_num)
      simpa [s, Real.volume_Icc] using ENNReal.ofReal_pos.mpr (sub_pos.mpr hexp_lt)
    exact hs_pos.ne'
  have hfi :
      ∫⁻ x in s, ENNReal.ofReal (standardLogNormalPDFReal x) ∂volume ≠ ∞ := by
    have hstd_apply :
        standardLogNormal s =
          ∫⁻ x in s, ENNReal.ofReal (standardLogNormalPDFReal x) ∂volume := by
      rw [standardLogNormal_eq_withDensity,
        MeasureTheory.withDensity_apply _ hs]
    rw [← hstd_apply]
    have hs_le_one : standardLogNormal s ≤ 1 := by
      calc
        standardLogNormal s ≤ standardLogNormal Set.univ :=
          MeasureTheory.measure_mono (subset_univ s)
        _ = 1 := by
              rw [standardLogNormal, Measure.map_apply (by fun_prop) MeasurableSet.univ]
              simp
    exact (lt_of_le_of_lt hs_le_one (by simp)).ne
  have hlt :
      ∀ᵐ x ∂volume,
        x ∈ s →
          ENNReal.ofReal (standardLogNormalPDFReal x) <
            ENNReal.ofReal (logNormalPerturbationPDFReal ⟨1, by simp⟩ x) := by
    filter_upwards with x hx
    have hosc : 0 < standardLogNormalPDFReal x * Real.sin (2 * Real.pi * Real.log x) :=
      standardLogNormalOscillationPosOnWitnessInterval hx
    have hbase : 0 ≤ standardLogNormalPDFReal x := standardLogNormalPDFReal_nonneg x
    have hreal :
        standardLogNormalPDFReal x <
          logNormalPerturbationPDFReal ⟨1, by simp⟩ x := by
      rw [logNormalPerturbationPDFReal]
      nlinarith
    have hpert_pos : 0 < logNormalPerturbationPDFReal ⟨1, by simp⟩ x := by
      rw [logNormalPerturbationPDFReal]
      nlinarith
    exact (ENNReal.ofReal_lt_ofReal_iff hpert_pos).2 hreal
  -- Proof comment: rewrite both measures as restricted density integrals on the fixed interval,
  -- then apply strict monotonicity to the pointwise density comparison.
  rw [standardLogNormal_eq_withDensity,
    logNormalPerturbationMeasure, MeasureTheory.withDensity_apply _ hs,
    MeasureTheory.withDensity_apply _ hs]
  exact MeasureTheory.setLIntegral_strict_mono hs hvol
    (measurable_logNormalPerturbationPDFReal ⟨1, by simp⟩).ennreal_ofReal hfi hlt

/-- The perturbation with parameter `α = 1` changes the mass of one
fixed positive interval, so it cannot equal the standard log-normal law. -/
private theorem logNormalPerturbationMeasureOne_ne_standardLogNormal :
    logNormalPerturbationMeasure ⟨1, by simp⟩ ≠ standardLogNormal := by
  intro hEq
  have hWitness := logNormalPerturbationMeasure_witnessInterval_gt_standard
  have hApply :=
    congrArg
      (fun μ : Measure ℝ ↦
        μ (Set.Icc (Real.exp (1 / 6 : ℝ)) (Real.exp (1 / 3 : ℝ)))) hEq
  exact hWitness.ne hApply.symm

/-- The standard log-normal law is moment indeterminate. Its parameter-one oscillatory
Stieltjes perturbation is a distinct probability law with the same finite moments. -/
theorem not_isMomentDeterminate_standardLogNormal :
    ¬ Measure.IsMomentDeterminate standardLogNormal := by
  intro hdet
  let α : Set.Icc (-1 : ℝ) 1 := ⟨1, by simp⟩
  rcases logNormalPerturbationMeasure_prob_and_moments α with ⟨hαprob, hαmom⟩
  have hαmoments :
      ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) (logNormalPerturbationMeasure α) := by
    intro n
    have hstd :
        Integrable (fun x : ℝ ↦ |x| ^ n * standardLogNormalPDFReal x) volume := by
      have hstd_law :
          Integrable (fun x : ℝ ↦ |x| ^ n)
            (volume.withDensity fun x ↦ ENNReal.ofReal (standardLogNormalPDFReal x)) := by
        simpa [standardLogNormal_eq_withDensity] using
          hdet.integrable_abs_pow n
      have hstd_raw :
          Integrable
            (fun x : ℝ ↦ |x| ^ n * (ENNReal.ofReal (standardLogNormalPDFReal x)).toReal)
            volume :=
        (MeasureTheory.integrable_withDensity_iff
          measurable_standardLogNormalPDFReal.ennreal_ofReal
          (Filter.Eventually.of_forall fun x ↦ by simp)
          (g := fun x : ℝ ↦ |x| ^ n)).1 hstd_law
      refine hstd_raw.congr ?_
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (standardLogNormalPDFReal_nonneg x)]
    have hdom :
        Integrable (fun x : ℝ ↦ |x| ^ n * logNormalPerturbationPDFReal α x) volume := by
      have hmeas :
          AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ n * logNormalPerturbationPDFReal α x)
            volume := by
        exact
          ((continuous_abs.measurable.pow_const n).mul
            (measurable_logNormalPerturbationPDFReal α)).aestronglyMeasurable
      refine
        Integrable.mono' (hstd.const_mul 2) hmeas ?_
      filter_upwards with x
      rcases logNormalPerturbationPDFReal_one_nonneg_le_two_mul x with ⟨hα_nonneg, hα_le⟩
      have habs_nonneg : 0 ≤ |x| ^ n := pow_nonneg (abs_nonneg x) n
      have hleft_nonneg : 0 ≤ |x| ^ n * logNormalPerturbationPDFReal α x := by
        exact mul_nonneg habs_nonneg hα_nonneg
      have hright_nonneg : 0 ≤ 2 * (|x| ^ n * standardLogNormalPDFReal x) := by
        exact mul_nonneg (by positivity)
          (mul_nonneg habs_nonneg (standardLogNormalPDFReal_nonneg x))
      have hnorm_eq :
          ‖2 * (|x| ^ n * standardLogNormalPDFReal x)‖ =
            2 * (|x| ^ n * standardLogNormalPDFReal x) := by
        simpa [Real.norm_eq_abs] using (abs_of_nonneg hright_nonneg)
      calc
        ‖|x| ^ n * logNormalPerturbationPDFReal α x‖
            = |x| ^ n * logNormalPerturbationPDFReal α x := by
                exact abs_of_nonneg hleft_nonneg
        _ ≤ |x| ^ n * (2 * standardLogNormalPDFReal x) := by
              gcongr
        _ = 2 * (|x| ^ n * standardLogNormalPDFReal x) := by ring
        _ = ‖2 * (|x| ^ n * standardLogNormalPDFReal x)‖ := hnorm_eq.symm
        _ ≤ 2 * (|x| ^ n * standardLogNormalPDFReal x) := le_of_eq hnorm_eq
    have hdom' :
        Integrable
          (fun x : ℝ ↦ |x| ^ n * (ENNReal.ofReal (logNormalPerturbationPDFReal α x)).toReal)
          volume := by
      refine hdom.congr ?_
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (logNormalPerturbationPDFReal_one_nonneg_le_two_mul x).1]
    refine
      (MeasureTheory.integrable_withDensity_iff
        (measurable_logNormalPerturbationPDFReal ⟨1, by simp⟩).ennreal_ofReal
        (Filter.Eventually.of_forall fun x ↦ by simp)
        (g := fun x : ℝ ↦ |x| ^ n)).2 ?_
    exact hdom'
  have hEq :
      logNormalPerturbationMeasure α = standardLogNormal := by
    exact (((Measure.isMomentDeterminate_iff _).1 hdet).2.2 hαprob hαmoments
      (fun n ↦ (hαmom n).symm)).symm
  exact logNormalPerturbationMeasureOne_ne_standardLogNormal hEq

end ProbabilityTheory
