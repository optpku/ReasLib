/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Moments.Determinacy
import ReasLib.Probability.Moments.AbsoluteMoment
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Independence from factorization of mixed moments

Nonnegative real random variables with finite moments and bounded normalized
absolute-moment roots are independent if all mixed powers are integrable and all
mixed moments factor into the corresponding marginal moments. The proof uses
moment determinacy to compare the marginal laws with laws obtained by weighting
the measure by a power or conditioning on an event.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The normalized `X^m`-tilt preserves the law of `Y` because the
tilted moments of `Y` agree with the original ones. -/
private theorem map_pow_tilt_eq_of_mixed_moments
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX_growth : HasFiniteAbsoluteMomentRootLimsup P X)
    (hY_det : IsMomentDeterminate P Y)
    (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (h_mixedMoments :
      ∀ m n : ℕ, Integrable (fun ω ↦ X ω ^ m * Y ω ^ n) P ∧
        ∫ ω, X ω ^ m * Y ω ^ n ∂P = moment X m P * moment Y n P)
    (m : ℕ) (hm : moment X m P ≠ 0) :
    Measure.map Y
        ((ENNReal.ofReal (moment X m P))⁻¹ •
          P.withDensity (fun ω ↦ ENNReal.ofReal (X ω ^ m))) =
      Measure.map Y P := by
  set ν0 : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (X ω ^ m)) with hν0def
  set νm : Measure Ω := (ENNReal.ofReal (moment X m P))⁻¹ • ν0 with hνmdef
  have hY_meas : Measurable Y := hY_det.1
  have hXpow_nonneg : ∀ ω, 0 ≤ X ω ^ m := by
    intro ω
    exact pow_nonneg (hX_nonneg ω) m
  have hXpow_integrable : Integrable (fun ω ↦ X ω ^ m) P := by
    rw [← integrable_abs_pow_iff_of_nonneg hX_nonneg]
    exact hX_growth.2.1 m
  have hMoment_nonneg : 0 ≤ moment X m P := by
    rw [moment]
    exact integral_nonneg_of_ae (ae_of_all _ hXpow_nonneg)
  have hf_meas : Measurable (fun ω ↦ ENNReal.ofReal (X ω ^ m)) := by
    -- Proof comment: the tilt density is the measurable nonnegative power `X^m`.
    exact (hX_growth.1.pow_const m).ennreal_ofReal
  have hf_top : ∀ᵐ ω ∂P, ENNReal.ofReal (X ω ^ m) < ⊤ := by
    filter_upwards with ω
    simp
  have hν0_univ : ν0 Set.univ = ENNReal.ofReal (moment X m P) := by
    -- Proof comment: the total mass of the unnormalized tilt is the `m`th moment of `X`.
    rw [hν0def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hXpow_integrable
      (ae_of_all _ hXpow_nonneg)]
    simp [moment, hXpow_nonneg]
  have hMoment_ofReal_ne : ENNReal.ofReal (moment X m P) ≠ 0 := by
    intro h0
    apply hm
    exact le_antisymm (by simpa [ENNReal.ofReal_eq_zero] using h0) hMoment_nonneg
  have hνm_prob : IsProbabilityMeasure νm := by
    constructor
    -- Proof comment: normalize the tilted mass by the inverse of `E[X^m]`.
    rw [hνmdef, Measure.smul_apply, hν0_univ]
    exact ENNReal.inv_mul_cancel hMoment_ofReal_ne ENNReal.ofReal_ne_top
  have hY_moments : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) νm := by
    intro n
    have hYpow_integrable_ν0 : Integrable (fun ω ↦ Y ω ^ n) ν0 := by
      -- Proof comment: integrability under the tilted law is equivalent to integrability of
      -- `X^m * Y^n` under `P`, which is exactly the mixed-moment hypothesis.
      rw [hν0def, MeasureTheory.integrable_withDensity_iff hf_meas hf_top]
      simpa [ENNReal.toReal_ofReal, hXpow_nonneg, smul_eq_mul, mul_comm, mul_left_comm,
        mul_assoc] using (h_mixedMoments m n).1
    have hYpow_integrable_νm : Integrable (fun ω ↦ Y ω ^ n) νm := by
      simpa [hνmdef] using
        hYpow_integrable_ν0.smul_measure (ENNReal.inv_ne_top.2 hMoment_ofReal_ne)
    exact (integrable_abs_pow_iff_of_nonneg hY_nonneg n).2 hYpow_integrable_νm
  have hMoments : ∀ n : ℕ, moment Y n νm = moment Y n P := by
    intro n
    -- Proof comment: compute the tilted moment, substitute mixed-moment factorization, and
    -- cancel the normalizing factor `E[X^m]`.
    rw [hνmdef, moment, MeasureTheory.integral_smul_measure, smul_eq_mul, hν0def,
      integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
    have hMixed :
        ∫ ω, (ENNReal.ofReal (X ω ^ m)).toReal • (Y ^ n) ω ∂P =
          moment X m P * moment Y n P := by
      simpa [ENNReal.toReal_ofReal, hXpow_nonneg, smul_eq_mul, mul_comm, mul_left_comm,
        mul_assoc] using (h_mixedMoments m n).2
    rw [hMixed]
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hMoment_nonneg]
    field_simp [hm]
  -- Proof comment: `Y` is moment determinate, so matching all tilted moments forces equality of
  -- the pushed-forward laws.
  have hmap : Measure.map Y P = Measure.map Y νm :=
    @IsMomentDeterminate.map_eq _ _ P Y hY_det _ _ νm hνm_prob Y hY_meas hY_moments
      (fun n ↦ (hMoments n).symm)
  simpa [hνmdef, hν0def] using hmap.symm

/-- The unnormalized `X^m`-weighted mass of a measurable set is the
`ENNReal.ofReal` image of the corresponding set integral. -/
private theorem withDensity_apply_eq_ofReal_setIntegral_pow
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX_growth : HasFiniteAbsoluteMomentRootLimsup P X)
    (hX_nonneg : ∀ ω, 0 ≤ X ω) (m : ℕ) {A : Set Ω} (hA : MeasurableSet A) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (X ω ^ m)) A =
      ENNReal.ofReal (∫ ω in A, X ω ^ m ∂P) := by
  have hXpow_nonneg : ∀ ω, 0 ≤ X ω ^ m := by
    intro ω
    exact pow_nonneg (hX_nonneg ω) m
  have hXpow_integrable : Integrable (fun ω ↦ X ω ^ m) P := by
    rw [← integrable_abs_pow_iff_of_nonneg hX_nonneg]
    exact hX_growth.2.1 m
  have hXpow_integrable_restrict : Integrable (fun ω ↦ X ω ^ m) (P.restrict A) :=
    hXpow_integrable.restrict
  have hXpow_nonneg_restrict : 0 ≤ᵐ[P.restrict A] fun ω ↦ X ω ^ m :=
    ae_restrict_of_ae (ae_of_all _ hXpow_nonneg)
  -- Proof comment: rewrite the weighted mass through `withDensity_apply`, then identify the
  -- resulting lower integral with the usual set integral of the nonnegative density.
  rw [MeasureTheory.withDensity_apply _ hA]
  simpa [Measure.restrict_apply, hA] using
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      hXpow_integrable_restrict hXpow_nonneg_restrict).symm

/-- Evaluating the normalized `X^m`-tilt on a measurable `Y`-event
gives back the original event mass. -/
private theorem pow_tilt_preimage_eq_of_mixed_moments
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX_growth : HasFiniteAbsoluteMomentRootLimsup P X)
    (hY_det : IsMomentDeterminate P Y)
    (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (h_mixedMoments :
      ∀ m n : ℕ, Integrable (fun ω ↦ X ω ^ m * Y ω ^ n) P ∧
        ∫ ω, X ω ^ m * Y ω ^ n ∂P = moment X m P * moment Y n P)
    (m : ℕ) (hm : moment X m P ≠ 0) {T : Set ℝ} (hT : MeasurableSet T) :
    ((ENNReal.ofReal (moment X m P))⁻¹ •
        P.withDensity (fun ω ↦ ENNReal.ofReal (X ω ^ m))) (Y ⁻¹' T) =
      P (Y ⁻¹' T) := by
  have hY_meas : Measurable Y := hY_det.1
  have hmap :=
    map_pow_tilt_eq_of_mixed_moments P X Y hX_growth hY_det hX_nonneg hY_nonneg
      h_mixedMoments m hm
  have hEval :
      ((ENNReal.ofReal (moment X m P))⁻¹ •
          P.withDensity (fun ω ↦ ENNReal.ofReal (X ω ^ m))) (Y ⁻¹' T) =
        P (Y ⁻¹' T) := by
    -- Proof comment: evaluate the equality of tilted pushforward laws on the measurable set `T`.
    simpa [Measure.map_apply_of_aemeasurable hY_meas.aemeasurable hT] using
      congrArg (fun μ : Measure ℝ => μ T) hmap
  -- Proof comment: evaluate the equality of tilted pushforward laws on the measurable set `T`.
  exact hEval

/-- The nonzero `X^m`-tilt identity can be rewritten directly as an
`ENNReal` equality for the weighted mass of a measurable `Y`-event. -/
private theorem ofReal_setIntegral_pow_preimage_eq_of_mixed_moments
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX_growth : HasFiniteAbsoluteMomentRootLimsup P X)
    (hY_det : IsMomentDeterminate P Y)
    (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (h_mixedMoments :
      ∀ m n : ℕ, Integrable (fun ω ↦ X ω ^ m * Y ω ^ n) P ∧
        ∫ ω, X ω ^ m * Y ω ^ n ∂P = moment X m P * moment Y n P)
    (m : ℕ) (hm : moment X m P ≠ 0) {T : Set ℝ} (hT : MeasurableSet T) :
    ENNReal.ofReal (∫ ω in Y ⁻¹' T, X ω ^ m ∂P) =
      ENNReal.ofReal (moment X m P) * P (Y ⁻¹' T) := by
  have hWeighted :
      (ENNReal.ofReal (moment X m P))⁻¹ *
          ENNReal.ofReal (∫ ω in Y ⁻¹' T, X ω ^ m ∂P) =
        P (Y ⁻¹' T) := by
    -- Proof comment: rewrite the tilted event mass using the normalized tilt and then replace the
    -- `withDensity` term by the weighted set integral.
    simpa [Measure.smul_apply,
      withDensity_apply_eq_ofReal_setIntegral_pow P hX_growth hX_nonneg m (hY_det.1 hT)] using
      pow_tilt_preimage_eq_of_mixed_moments P X Y hX_growth hY_det hX_nonneg hY_nonneg
        h_mixedMoments m hm hT
  have hMoment_nonneg : 0 ≤ moment X m P := by
    rw [moment]
    exact integral_nonneg_of_ae (ae_of_all _ fun ω ↦ pow_nonneg (hX_nonneg ω) m)
  have hMoment_ofReal_ne : ENNReal.ofReal (moment X m P) ≠ 0 := by
    intro h0
    apply hm
    exact le_antisymm (by simpa [ENNReal.ofReal_eq_zero] using h0) hMoment_nonneg
  -- Proof comment: multiply the normalized identity back by `E[X^m]` entirely inside `ENNReal`.
  calc
    ENNReal.ofReal (∫ ω in Y ⁻¹' T, X ω ^ m ∂P)
        = (ENNReal.ofReal (moment X m P) * (ENNReal.ofReal (moment X m P))⁻¹) *
            ENNReal.ofReal (∫ ω in Y ⁻¹' T, X ω ^ m ∂P) := by
              rw [ENNReal.mul_inv_cancel hMoment_ofReal_ne ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal (moment X m P) *
          ((ENNReal.ofReal (moment X m P))⁻¹ *
            ENNReal.ofReal (∫ ω in Y ⁻¹' T, X ω ^ m ∂P)) := by
              rw [mul_assoc]
    _ = ENNReal.ofReal (moment X m P) * P (Y ⁻¹' T) := by rw [hWeighted]

/-- The power tilt gives the weighted-event identity
`E[X^m 1_{Y ∈ T}] = E[X^m] P[Y ∈ T]` for measurable `T`. -/
private theorem setIntegral_pow_preimage_eq_moment_mul_measure
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX_growth : HasFiniteAbsoluteMomentRootLimsup P X)
    (hY_det : IsMomentDeterminate P Y)
    (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (h_mixedMoments :
      ∀ m n : ℕ, Integrable (fun ω ↦ X ω ^ m * Y ω ^ n) P ∧
        ∫ ω, X ω ^ m * Y ω ^ n ∂P = moment X m P * moment Y n P)
    (m : ℕ) {T : Set ℝ} (hT : MeasurableSet T) :
    ∫ ω in Y ⁻¹' T, X ω ^ m ∂P = moment X m P * (P (Y ⁻¹' T)).toReal := by
  have hYT_meas : MeasurableSet (Y ⁻¹' T) := hY_det.1 hT
  have hXpow_nonneg : ∀ ω, 0 ≤ X ω ^ m := by
    intro ω
    exact pow_nonneg (hX_nonneg ω) m
  have hIntegral_nonneg : 0 ≤ ∫ ω in Y ⁻¹' T, X ω ^ m ∂P := by
    -- Proof comment: the weighted set integral is nonnegative because `X^m` is pointwise
    -- nonnegative on the restricted event.
    exact integral_nonneg_of_ae (ae_of_all _ hXpow_nonneg)
  by_cases hm : moment X m P = 0
  · have hWeighted_zero :
        P.withDensity (fun ω ↦ ENNReal.ofReal (X ω ^ m)) (Y ⁻¹' T) = 0 := by
      -- Proof comment: when `E[X^m] = 0`, the full weighted mass is zero, hence every measurable
      -- `Y`-event has zero weighted mass by monotonicity.
      apply le_antisymm
      · calc
          P.withDensity (fun ω ↦ ENNReal.ofReal (X ω ^ m)) (Y ⁻¹' T)
              ≤ P.withDensity (fun ω ↦ ENNReal.ofReal (X ω ^ m)) Set.univ := by
                  exact measure_mono (by intro ω hω; simp)
          _ = 0 := by
                rw [withDensity_apply_eq_ofReal_setIntegral_pow P hX_growth hX_nonneg m
                  MeasurableSet.univ]
                have hMoment_zero : ∫ ω, X ω ^ m ∂P = 0 := by
                  simpa [moment] using hm
                have hMoment_zero_univ : ∫ ω in Set.univ, X ω ^ m ∂P = 0 := by
                  simpa using hMoment_zero
                rw [hMoment_zero_univ]
                simp
      · exact bot_le
    have hIntegral_nonpos : ∫ ω in Y ⁻¹' T, X ω ^ m ∂P ≤ 0 := by
      rw [withDensity_apply_eq_ofReal_setIntegral_pow P hX_growth hX_nonneg m hYT_meas]
        at hWeighted_zero
      simpa [ENNReal.ofReal_eq_zero] using hWeighted_zero
    have hIntegral_zero : ∫ ω in Y ⁻¹' T, X ω ^ m ∂P = 0 :=
      le_antisymm hIntegral_nonpos hIntegral_nonneg
    -- Proof comment: both sides are forced to zero in the vanishing-moment branch.
    simp [hm, hIntegral_zero]
  · have hIntegral_enn :=
      ofReal_setIntegral_pow_preimage_eq_of_mixed_moments P X Y hX_growth hY_det hX_nonneg hY_nonneg
        h_mixedMoments m hm hT
    have hMoment_nonneg : 0 ≤ moment X m P := by
      rw [moment]
      exact integral_nonneg_of_ae (ae_of_all _ hXpow_nonneg)
    -- Proof comment: after the nonzero branch is normalized in `ENNReal`, a single `toReal`
    -- conversion recovers the textbook real-valued weighted-event identity.
    calc
      ∫ ω in Y ⁻¹' T, X ω ^ m ∂P
          = ENNReal.toReal (ENNReal.ofReal (∫ ω in Y ⁻¹' T, X ω ^ m ∂P)) := by
              simp [hIntegral_nonneg]
      _ = ENNReal.toReal (ENNReal.ofReal (moment X m P) * P (Y ⁻¹' T)) := by
            exact congrArg ENNReal.toReal hIntegral_enn
      _ = moment X m P * (P (Y ⁻¹' T)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMoment_nonneg]

/-- Conditioning on a measurable `Y`-event does not change the law of
`X`, because all conditioned moments of `X` agree with the original ones. -/
private theorem map_cond_preimage_eq_of_mixed_moments
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX_growth : HasFiniteAbsoluteMomentRootLimsup P X)
    (hY_growth : HasFiniteAbsoluteMomentRootLimsup P Y)
    (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (h_mixedMoments :
      ∀ m n : ℕ, Integrable (fun ω ↦ X ω ^ m * Y ω ^ n) P ∧
        ∫ ω, X ω ^ m * Y ω ^ n ∂P = moment X m P * moment Y n P)
    {T : Set ℝ} (hT : MeasurableSet T) (hPT : P (Y ⁻¹' T) ≠ 0) :
    (P[|Y ⁻¹' T]).map X = P.map X := by
  let A : Set Ω := Y ⁻¹' T
  have hX_det : IsMomentDeterminate P X :=
    isMomentDeterminate_of_rootLimsup P hX_growth
  have hY_det : IsMomentDeterminate P Y :=
    isMomentDeterminate_of_rootLimsup P hY_growth
  -- Proof comment: the generic conditional-law helper reduces this step to the textbook weighted
  -- identity on `A = {ω | Y ω ∈ T}`.
  refine map_cond_eq_of_weighted_moments P X hX_det hX_growth.2.1 (hY_growth.1 hT) hPT ?_
  intro n
  simpa [A] using
    setIntegral_pow_preimage_eq_moment_mul_measure P X Y hX_growth hY_det hX_nonneg hY_nonneg
      h_mixedMoments n hT

/-- Under a probability measure, nonnegative real random variables with finite absolute moments
and bounded normalized absolute-moment roots are independent if all mixed powers are integrable
and all mixed moments factorize as `E[X^m Y^n] = E[X^m] E[Y^n]`. -/
theorem indepFun_of_mixed_moments_of_rootLimsup
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX_growth : HasFiniteAbsoluteMomentRootLimsup P X)
    (hY_growth : HasFiniteAbsoluteMomentRootLimsup P Y)
    (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (h_mixedMoments :
      ∀ m n : ℕ, Integrable (fun ω ↦ X ω ^ m * Y ω ^ n) P ∧
        ∫ ω, X ω ^ m * Y ω ^ n ∂P = moment X m P * moment Y n P) :
    IndepFun X Y P := by
  have hX_meas : Measurable X := hX_growth.1
  have hY_meas : Measurable Y := hY_growth.1
  -- For a measurable event in `Y`, the normalized power tilt gives the weighted event
  -- moments of `X`. Moment determinacy then compares the conditioned and original laws.
  rw [ProbabilityTheory.indepFun_iff_indepSet_preimage hX_meas hY_meas]
  intro S T hS hT
  by_cases hPT : P (Y ⁻¹' T) = 0
  · -- If `Y ∈ T` has zero probability, then every rectangle over that event has zero probability.
    have hsubset : X ⁻¹' S ∩ Y ⁻¹' T ⊆ Y ⁻¹' T := by
      intro ω hω
      exact hω.2
    have hInter : P (X ⁻¹' S ∩ Y ⁻¹' T) = 0 := measure_mono_null hsubset hPT
    rw [indepSet_iff_measure_inter_eq_mul (hX_meas hS) (hY_meas hT) P]
    rw [hInter, hPT]
    simp
  · let A : Set Ω := Y ⁻¹' T
    have hMap :
        (P[|A]).map X = P.map X :=
      map_cond_preimage_eq_of_mixed_moments P X Y hX_growth hY_growth hX_nonneg
        hY_nonneg h_mixedMoments hT hPT
    have hEval : P[X ⁻¹' S | A] = P (X ⁻¹' S) := by
      simpa [A, Measure.map_apply_of_aemeasurable hX_meas.aemeasurable hS] using
        congrArg (fun μ : Measure ℝ => μ S) hMap
    have hMul := congrArg (fun x : ENNReal => x * P A) hEval
    rw [indepSet_iff_measure_inter_eq_mul (hX_meas hS) (hY_meas hT) P]
    simpa [A, ProbabilityTheory.cond_mul_eq_inter (hY_meas hT) (X ⁻¹' S) P,
      Set.inter_comm, Set.inter_left_comm, Set.inter_assoc, mul_assoc, mul_left_comm, mul_comm]
      using hMul

end ProbabilityTheory
