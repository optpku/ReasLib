/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean-square bounds for independent sample averages

For a batch of independent samples with a common law, the mean square of the
average of a centered vector observable is bounded by the common second-moment
bound divided by the batch size. Independence and centering make the expected
cross inner products vanish. Adding a deterministic vector increases the mean
square by its squared norm. The module also shows that centering a random
vector at its expectation preserves square integrability and can only decrease
its second moment.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace ProbabilityTheory

universe u v

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
/-- The average of independent, identically distributed centered vectors has integrable
squared norm, with mean square bounded by the common second-moment bound divided by the
batch size. -/
theorem independentBatchMeanSquare_le
    (value : Ξ → E)
    (sample : ℕ → Ω → Ξ) (batch : ℕ+)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (sample i) ν P)
    (hindependent : ProbabilityTheory.iIndepFun sample P)
    (hvalue : Integrable value ν) (hmean : ∫ ξ, value ξ ∂ν = 0)
    (hsquare : Integrable (fun ξ ↦ ‖value ξ‖ ^ 2) ν)
    (secondMoment : ℝ)
    (hsecond : (∫ ξ, ‖value ξ‖ ^ 2 ∂ν) ≤ secondMoment) :
    Integrable (fun ω ↦
      ‖(batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value (sample i ω)‖ ^ 2) P ∧
      (∫ ω, ‖(batch : ℝ)⁻¹ •
        ∑ i ∈ Finset.range batch, value (sample i ω)‖ ^ 2 ∂P) ≤
          secondMoment / (batch : ℝ) := by
  classical
  have hvalueRandom (i : ℕ) : Integrable (fun ω ↦ value (sample i ω)) P := by
    have hmap : Integrable value (P.map (sample i)) := by
      rwa [(hlaw i).map_eq]
    exact hmap.comp_aemeasurable (hlaw i).aemeasurable
  have hsquareRandom (i : ℕ) :
      Integrable (fun ω ↦ ‖value (sample i ω)‖ ^ 2) P := by
    have hmap : Integrable (fun ξ ↦ ‖value ξ‖ ^ 2) (P.map (sample i)) := by
      rwa [(hlaw i).map_eq]
    exact hmap.comp_aemeasurable (hlaw i).aemeasurable
  have hmeanRandom (i : ℕ) : (∫ ω, value (sample i ω) ∂P) = 0 := by
    -- Transport the centering identity along the common sample law.
    simpa only [Function.comp_apply, hmean] using
      (hlaw i).integral_comp hvalue.aestronglyMeasurable
  have hsecondRandom (i : ℕ) :
      (∫ ω, ‖value (sample i ω)‖ ^ 2 ∂P) ≤ secondMoment := by
    calc
      (∫ ω, ‖value (sample i ω)‖ ^ 2 ∂P) =
          ∫ ξ, ‖value ξ‖ ^ 2 ∂ν := by
        simpa only [Function.comp_apply] using
          (hlaw i).integral_comp hsquare.aestronglyMeasurable
      _ ≤ secondMoment := hsecond
  have hindependentValue :
      ProbabilityTheory.iIndepFun (fun i ω ↦ value (sample i ω)) P := by
    apply hindependent.comp₀ (fun _ ↦ value)
    · exact fun i ↦ (hlaw i).aemeasurable
    · intro i
      rw [(hlaw i).map_eq]
      exact hvalue.aemeasurable
  have hcrossIntegrable (i j : ℕ) :
      Integrable (fun ω ↦ inner ℝ (value (sample i ω)) (value (sample j ω))) P := by
    by_cases hij : i = j
    · subst j
      simpa only [real_inner_self_eq_norm_sq] using hsquareRandom i
    · have hbilinear := (hindependentValue.indepFun hij).integrable_bilin
        (hvalueRandom i) (hvalueRandom j)
        (innerSL ℝ)
      exact hbilinear.congr (Filter.Eventually.of_forall fun ω ↦
        innerSL_apply_apply ℝ (value (sample i ω)) (value (sample j ω)))
  have hcrossIntegral (i j : ℕ) (hij : i ≠ j) :
      (∫ ω, inner ℝ (value (sample i ω)) (value (sample j ω)) ∂P) = 0 := by
    have hbilinear := (hindependentValue.indepFun hij).integral_bilin
      (hvalueRandom i) (hvalueRandom j)
      (innerSL ℝ)
    calc
      (∫ ω, inner ℝ (value (sample i ω)) (value (sample j ω)) ∂P) =
          ∫ ω, innerSL ℝ (value (sample i ω)) (value (sample j ω)) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω ↦
          (innerSL_apply_apply ℝ
            (value (sample i ω)) (value (sample j ω))).symm
      _ = innerSL ℝ (∫ ω, value (sample i ω) ∂P)
            (∫ ω, value (sample j ω) ∂P) := hbilinear
      _ =
          inner ℝ (∫ ω, value (sample i ω) ∂P)
            (∫ ω, value (sample j ω) ∂P) := by
        exact innerSL_apply_apply ℝ _ _
      _ = 0 := by rw [hmeanRandom i, hmeanRandom j, inner_zero_left]
  have havgIdentity (ω : Ω) :
      ‖(batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value (sample i ω)‖ ^ 2 =
        (batch : ℝ)⁻¹ ^ 2 *
          ∑ i ∈ Finset.range batch, ∑ j ∈ Finset.range batch,
            inner ℝ (value (sample j ω)) (value (sample i ω)) := by
    -- Bilinearity expands the squared norm into diagonal and cross terms.
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_smul_left, inner_smul_right, inner_sum, sum_inner,
      starRingEnd_apply, star_trivial]
    calc
      (batch : ℝ)⁻¹ * ∑ i ∈ Finset.range batch,
          (batch : ℝ)⁻¹ * ∑ j ∈ Finset.range batch,
            inner ℝ (value (sample j ω)) (value (sample i ω)) =
          ∑ i ∈ Finset.range batch,
            (batch : ℝ)⁻¹ * ((batch : ℝ)⁻¹ *
              ∑ j ∈ Finset.range batch,
                inner ℝ (value (sample j ω)) (value (sample i ω))) := by
        rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range batch, (batch : ℝ)⁻¹ ^ 2 *
            ∑ j ∈ Finset.range batch,
              inner ℝ (value (sample j ω)) (value (sample i ω)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (batch : ℝ)⁻¹ ^ 2 *
          ∑ i ∈ Finset.range batch, ∑ j ∈ Finset.range batch,
            inner ℝ (value (sample j ω)) (value (sample i ω)) := by
        symm
        rw [Finset.mul_sum]
  have hdoubleIntegrable : Integrable (fun ω ↦
      ∑ i ∈ Finset.range batch, ∑ j ∈ Finset.range batch,
        inner ℝ (value (sample j ω)) (value (sample i ω))) P := by
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hcrossIntegrable j i
  have havgIntegrable : Integrable (fun ω ↦
      ‖(batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value (sample i ω)‖ ^ 2) P := by
    exact ((hdoubleIntegrable.const_mul ((batch : ℝ)⁻¹ ^ 2)).congr
      (Filter.Eventually.of_forall fun ω ↦ (havgIdentity ω).symm))
  refine ⟨havgIntegrable, ?_⟩
  -- Cross terms vanish by independence and centering; only one second moment
  -- remains for each of the `batch` diagonal terms.
  calc
    (∫ ω, ‖(batch : ℝ)⁻¹ •
        ∑ i ∈ Finset.range batch, value (sample i ω)‖ ^ 2 ∂P) =
        (batch : ℝ)⁻¹ ^ 2 *
          ∑ i ∈ Finset.range batch, ∑ j ∈ Finset.range batch,
            ∫ ω, inner ℝ (value (sample j ω)) (value (sample i ω)) ∂P := by
      rw [integral_congr_ae (Filter.Eventually.of_forall havgIdentity),
        integral_const_mul, integral_finsetSum _ (fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hcrossIntegrable j i)]
      apply congrArg ((batch : ℝ)⁻¹ ^ 2 * ·)
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum _ (fun j _ ↦ hcrossIntegrable j i)]
    _ = (batch : ℝ)⁻¹ ^ 2 *
          ∑ i ∈ Finset.range batch,
            ∫ ω, ‖value (sample i ω)‖ ^ 2 ∂P := by
      apply congrArg ((batch : ℝ)⁻¹ ^ 2 * ·)
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω ↦
          real_inner_self_eq_norm_sq (value (sample i ω))
      · intro j hj hji
        exact hcrossIntegral j i hji
      · exact fun hiMissing ↦ (hiMissing hi).elim
    _ ≤ (batch : ℝ)⁻¹ ^ 2 *
          ∑ _i ∈ Finset.range batch, secondMoment := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ hsecondRandom i) (sq_nonneg _)
    _ = secondMoment / (batch : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hbatch : (batch : ℝ) ≠ 0 := by positivity
      field_simp

omit [IsProbabilityMeasure ν] in
/-- Adding a deterministic vector to a centered batch
average adds exactly its squared norm to the batch mean square. -/
theorem independentBatchShiftedMeanSquare_le
    (value : Ξ → E)
    (sample : ℕ → Ω → Ξ) (batch : ℕ+)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (sample i) ν P)
    (hindependent : ProbabilityTheory.iIndepFun sample P)
    (hvalue : Integrable value ν) (hmean : ∫ ξ, value ξ ∂ν = 0)
    (hsquare : Integrable (fun ξ ↦ ‖value ξ‖ ^ 2) ν)
    (secondMoment : ℝ)
    (hsecond : (∫ ξ, ‖value ξ‖ ^ 2 ∂ν) ≤ secondMoment)
    (a : E) :
    Integrable (fun ω ↦
      ‖a + (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value (sample i ω)‖ ^ 2) P ∧
      (∫ ω, ‖a + (batch : ℝ)⁻¹ •
        ∑ i ∈ Finset.range batch, value (sample i ω)‖ ^ 2 ∂P) ≤
          ‖a‖ ^ 2 + secondMoment / (batch : ℝ) := by
  classical
  let average : Ω → E := fun ω ↦
    (batch : ℝ)⁻¹ • ∑ i ∈ Finset.range batch, value (sample i ω)
  have hvalueRandom (i : ℕ) : Integrable (fun ω ↦ value (sample i ω)) P := by
    have hmap : Integrable value (P.map (sample i)) := by
      rwa [(hlaw i).map_eq]
    exact hmap.comp_aemeasurable (hlaw i).aemeasurable
  have hmeanRandom (i : ℕ) : (∫ ω, value (sample i ω) ∂P) = 0 := by
    simpa only [Function.comp_apply, hmean] using
      (hlaw i).integral_comp hvalue.aestronglyMeasurable
  have hsum : Integrable
      (fun ω ↦ ∑ i ∈ Finset.range batch, value (sample i ω)) P :=
    integrable_finsetSum _ fun i _ ↦ hvalueRandom i
  have haverage : Integrable average P := by
    unfold average
    change Integrable
      ((batch : ℝ)⁻¹ •
        (fun ω ↦ ∑ i ∈ Finset.range batch, value (sample i ω))) P
    exact hsum.smul ((batch : ℝ)⁻¹)
  have haverageMean : (∫ ω, average ω ∂P) = 0 := by
    simp only [average]
    rw [integral_smul, integral_finsetSum _ (fun i _ ↦ hvalueRandom i)]
    simp only [hmeanRandom, Finset.sum_const_zero, smul_zero]
  have hbatch := independentBatchMeanSquare_le value sample batch hlaw hindependent
    hvalue hmean hsquare secondMoment hsecond
  have haverageSquare : Integrable (fun ω ↦ ‖average ω‖ ^ 2) P := by
    simpa only [average] using hbatch.1
  have hinner : Integrable (fun ω ↦ inner ℝ a (average ω)) P :=
    haverage.const_inner a
  have hexpanded : Integrable (fun ω ↦
      ‖a‖ ^ 2 + 2 * inner ℝ a (average ω) + ‖average ω‖ ^ 2) P :=
    ((integrable_const _).add (hinner.const_mul 2)).add haverageSquare
  have hshifted : Integrable (fun ω ↦ ‖a + average ω‖ ^ 2) P := by
    exact hexpanded.congr (Filter.Eventually.of_forall fun ω ↦
      (norm_add_sq_real a (average ω)).symm)
  refine ⟨by simpa only [average] using hshifted, ?_⟩
  calc
    (∫ ω, ‖a + (batch : ℝ)⁻¹ •
        ∑ i ∈ Finset.range batch, value (sample i ω)‖ ^ 2 ∂P) =
        ∫ ω, (‖a‖ ^ 2 + 2 * inner ℝ a (average ω)) +
          ‖average ω‖ ^ 2 ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω ↦ by
        simp only [average, norm_add_sq_real]
    _ = ‖a‖ ^ 2 + 2 * inner ℝ a (∫ ω, average ω ∂P) +
          ∫ ω, ‖average ω‖ ^ 2 ∂P := by
      calc
        (∫ ω, (‖a‖ ^ 2 + 2 * inner ℝ a (average ω)) +
            ‖average ω‖ ^ 2 ∂P) =
            (∫ ω, ‖a‖ ^ 2 + 2 * inner ℝ a (average ω) ∂P) +
              ∫ ω, ‖average ω‖ ^ 2 ∂P :=
          integral_add ((integrable_const _).add (hinner.const_mul 2)) haverageSquare
        _ = ((∫ _ω, ‖a‖ ^ 2 ∂P) +
              ∫ ω, 2 * inner ℝ a (average ω) ∂P) +
              ∫ ω, ‖average ω‖ ^ 2 ∂P := by
          rw [integral_add (integrable_const _) (hinner.const_mul 2)]
        _ = ‖a‖ ^ 2 + 2 * inner ℝ a (∫ ω, average ω ∂P) +
              ∫ ω, ‖average ω‖ ^ 2 ∂P := by
          rw [integral_const, integral_const_mul, integral_inner haverage a]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ = ‖a‖ ^ 2 + ∫ ω, ‖average ω‖ ^ 2 ∂P := by rw [haverageMean]; simp
    _ ≤ ‖a‖ ^ 2 + secondMoment / (batch : ℝ) := by
      exact add_le_add le_rfl (by simpa only [average] using hbatch.2)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Centering a square-integrable random vector at its mean preserves integrability of
its squared norm and cannot increase its second moment. -/
theorem centeredMeanSquare_le
    (value : Ξ → E)
    (mean : E)
    (hvalue : Integrable value ν) (hmean : ∫ ξ, value ξ ∂ν = mean)
    (hsquare : Integrable (fun ξ ↦ ‖value ξ‖ ^ 2) ν)
    (secondMoment : ℝ)
    (hsecond : (∫ ξ, ‖value ξ‖ ^ 2 ∂ν) ≤ secondMoment) :
    Integrable (fun ξ ↦ ‖value ξ - mean‖ ^ 2) ν ∧
      (∫ ξ, ‖value ξ - mean‖ ^ 2 ∂ν) ≤ secondMoment := by
  have hinner : Integrable (fun ξ ↦ inner ℝ (value ξ) mean) ν :=
    hvalue.inner_const mean
  have hexpanded : Integrable (fun ξ ↦
      ‖value ξ‖ ^ 2 - 2 * inner ℝ (value ξ) mean + ‖mean‖ ^ 2) ν :=
    (hsquare.sub (hinner.const_mul 2)).add (integrable_const _)
  have hcentered : Integrable (fun ξ ↦ ‖value ξ - mean‖ ^ 2) ν := by
    exact hexpanded.congr (Filter.Eventually.of_forall fun ξ ↦
      (norm_sub_sq_real (value ξ) mean).symm)
  refine ⟨hcentered, ?_⟩
  have hinnerIntegral :
      (∫ ξ, inner ℝ (value ξ) mean ∂ν) = ‖mean‖ ^ 2 := by
    calc
      (∫ ξ, inner ℝ (value ξ) mean ∂ν) =
          ∫ ξ, inner ℝ mean (value ξ) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ξ ↦ real_inner_comm _ _
      _ = inner ℝ mean (∫ ξ, value ξ ∂ν) := integral_inner hvalue mean
      _ = ‖mean‖ ^ 2 := by rw [hmean, real_inner_self_eq_norm_sq]
  calc
    (∫ ξ, ‖value ξ - mean‖ ^ 2 ∂ν) =
        (∫ ξ, ‖value ξ‖ ^ 2 ∂ν) - ‖mean‖ ^ 2 := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
          norm_sub_sq_real (value ξ) mean)]
      calc
        (∫ ξ, (‖value ξ‖ ^ 2 - 2 * inner ℝ (value ξ) mean) +
            ‖mean‖ ^ 2 ∂ν) =
            (∫ ξ, ‖value ξ‖ ^ 2 - 2 * inner ℝ (value ξ) mean ∂ν) +
              ∫ _ξ, ‖mean‖ ^ 2 ∂ν :=
          integral_add (hsquare.sub (hinner.const_mul 2)) (integrable_const _)
        _ = ((∫ ξ, ‖value ξ‖ ^ 2 ∂ν) -
              ∫ ξ, 2 * inner ℝ (value ξ) mean ∂ν) +
              ∫ _ξ, ‖mean‖ ^ 2 ∂ν := by
          rw [integral_sub hsquare (hinner.const_mul 2)]
        _ = (∫ ξ, ‖value ξ‖ ^ 2 ∂ν) - ‖mean‖ ^ 2 := by
          rw [integral_const_mul, hinnerIntegral, integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          ring
    _ ≤ ∫ ξ, ‖value ξ‖ ^ 2 ∂ν := sub_le_self _ (sq_nonneg _)
    _ ≤ secondMoment := hsecond

end ProbabilityTheory

end
