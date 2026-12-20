/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation
public import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual approximations of total variation

A dual approximation takes the supremum of penalized divergence integrals over admissible
test fields. For a continuous penalty that vanishes at zero, the fixed-field integral
is affine in the `L¹` input and the supremum is convex as an extended-real function.
The smooth norm and Huber approximations also satisfy convexity inequalities.

On a finite-measure domain the smooth norm approximation lies above total variation
with an additive error bounded by `β` times the domain volume. The Huber approximation
lies below total variation with an additive error bounded by `ε / 2` times the volume.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

open scoped VariationalRegularization.Approximation

/-- For positive `β` on a finite-measure domain, the smooth norm penalty
`β * √(1 - ‖v‖²)` of an admissible test field is integrable. -/
lemma smoothNormPenalty_integrable
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ)
    (hβ : 0 < β)
    (v : AdmissibleTestField Ω) :
    MeasureTheory.Integrable
      (fun x ↦ β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2))
      (domainMeasure Ω) := by
  -- On a finite-measure domain, continuity plus the uniform bound by `β` gives integrability.
  have hcont :
      Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) := by
    have hv : Continuous v.toTestFunction := v.toTestFunction.continuous
    exact (Real.continuous_sqrt.comp
      (continuous_const.sub ((hv.norm).pow 2))).const_mul β
  refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable β ?_
  rw [domainMeasure_def, MeasureTheory.ae_restrict_iff']
  · filter_upwards with x hx
    have hnormle : ‖v.toTestFunction x‖ ≤ 1 := v.norm_le_one x hx
    have hsq_le : ‖v.toTestFunction x‖ ^ 2 ≤ 1 := by
      nlinarith [hnormle, norm_nonneg (v.toTestFunction x)]
    have hinside_nonneg : 0 ≤ 1 - ‖v.toTestFunction x‖ ^ 2 := sub_nonneg.mpr hsq_le
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) :=
      Real.sqrt_nonneg _
    have hsqrt_le_one : Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) ≤ 1 := by
      nlinarith [Real.sq_sqrt hinside_nonneg, hsqrt_nonneg]
    have hmul_nonneg :
        0 ≤ β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) :=
      mul_nonneg (le_of_lt hβ) hsqrt_nonneg
    simpa [Real.norm_of_nonneg hmul_nonneg] using
      mul_le_mul_of_nonneg_left hsqrt_le_one (le_of_lt hβ)
  · exact Ω.2.measurableSet

/-- The smooth penalty integrand is nonnegative almost everywhere. -/
private lemma smoothPenalty_nonneg_ae
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (β : ℝ)
    (hβ : 0 < β)
    (v : AdmissibleTestField Ω) :
    ∀ᵐ x ∂domainMeasure Ω,
      0 ≤ β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) := by
  -- The square-root factor is nonnegative, and the scalar `β` is positive.
  rw [domainMeasure_def, MeasureTheory.ae_restrict_iff']
  · filter_upwards with x hx
    have hnormle : ‖v.toTestFunction x‖ ≤ 1 := v.norm_le_one x hx
    have hsq_le : ‖v.toTestFunction x‖ ^ 2 ≤ 1 := by
      nlinarith [hnormle, norm_nonneg (v.toTestFunction x)]
    have hinside_nonneg : 0 ≤ 1 - ‖v.toTestFunction x‖ ^ 2 := sub_nonneg.mpr hsq_le
    exact mul_nonneg (le_of_lt hβ) (Real.sqrt_nonneg _)
  · exact Ω.2.measurableSet

/-- The smooth penalty integral is bounded by `β * Vol(Ω)`. -/
private lemma smoothPenaltyIntegral_le_volume
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ)
    (hβ : 0 < β)
    (v : AdmissibleTestField Ω) :
    ∫ x, β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) ∂domainMeasure Ω ≤
      β * (domainMeasure Ω Set.univ).toReal := by
  -- Compare the penalty integrand with the constant function `β` and integrate that bound.
  have hbound :
      ∀ᵐ x ∂domainMeasure Ω,
        β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) ≤ β := by
    rw [domainMeasure_def, MeasureTheory.ae_restrict_iff']
    · filter_upwards with x hx
      have hnormle : ‖v.toTestFunction x‖ ≤ 1 := v.norm_le_one x hx
      have hsq_le : ‖v.toTestFunction x‖ ^ 2 ≤ 1 := by
        nlinarith [hnormle, norm_nonneg (v.toTestFunction x)]
      have hinside_nonneg : 0 ≤ 1 - ‖v.toTestFunction x‖ ^ 2 := sub_nonneg.mpr hsq_le
      have hsqrt_le_one : Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) ≤ 1 := by
        have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) := Real.sqrt_nonneg _
        nlinarith [Real.sq_sqrt hinside_nonneg, hsqrt_nonneg]
      exact mul_le_of_le_one_right (le_of_lt hβ) hsqrt_le_one
    · exact Ω.2.measurableSet
  have hmono := MeasureTheory.integral_mono_ae
    (smoothNormPenalty_integrable β hβ v)
    (MeasureTheory.integrable_const β)
    hbound
  simpa [MeasureTheory.integral_const, MeasureTheory.measureReal_def, mul_comm] using hmono

/-- The Huber penalty integrand is integrable on the finite domain. -/
private lemma huberPenaltyIntegrable
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (ε : ℝ)
    (hε : 0 < ε)
    (v : AdmissibleTestField Ω) :
    MeasureTheory.Integrable
      (fun x ↦ (ε / 2) * ‖v.toTestFunction x‖ ^ 2)
      (domainMeasure Ω) := by
  -- On a finite-measure domain, continuity plus the uniform bound by `ε / 2` gives integrability.
  have hcont :
      Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        (ε / 2) * ‖v.toTestFunction x‖ ^ 2 := by
    have hv : Continuous v.toTestFunction := v.toTestFunction.continuous
    exact ((hv.norm).pow 2).const_mul (ε / 2)
  refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable (ε / 2) ?_
  rw [domainMeasure_def, MeasureTheory.ae_restrict_iff']
  · filter_upwards with x hx
    have hnormle : ‖v.toTestFunction x‖ ≤ 1 := v.norm_le_one x hx
    have hsq_le : ‖v.toTestFunction x‖ ^ 2 ≤ 1 := by
      nlinarith [hnormle, norm_nonneg (v.toTestFunction x)]
    have hmul_nonneg :
        0 ≤ (ε / 2) * ‖v.toTestFunction x‖ ^ 2 := by
      positivity
    simpa [Real.norm_of_nonneg hmul_nonneg] using
      mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ ε / 2)
  · exact Ω.2.measurableSet

/-- The Huber penalty integrand is nonnegative almost everywhere. -/
private lemma huberPenalty_nonneg_ae
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (hε : 0 < ε)
    (v : AdmissibleTestField Ω) :
    ∀ᵐ x ∂domainMeasure Ω,
      0 ≤ (ε / 2) * ‖v.toTestFunction x‖ ^ 2 := by
  -- Both factors in the Huber penalty are nonnegative.
  filter_upwards with x
  positivity

/-- The Huber penalty integral is bounded by `(ε / 2) * Vol(Ω)`. -/
private lemma huberPenaltyIntegral_le_volume
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (ε : ℝ)
    (hε : 0 < ε)
    (v : AdmissibleTestField Ω) :
    ∫ x, (ε / 2) * ‖v.toTestFunction x‖ ^ 2 ∂domainMeasure Ω ≤
      (ε / 2) * (domainMeasure Ω Set.univ).toReal := by
  -- Compare the Huber penalty with the constant function `ε / 2` and integrate that bound.
  have hbound :
      ∀ᵐ x ∂domainMeasure Ω,
        (ε / 2) * ‖v.toTestFunction x‖ ^ 2 ≤ ε / 2 := by
    rw [domainMeasure_def, MeasureTheory.ae_restrict_iff']
    · filter_upwards with x hx
      have hnormle : ‖v.toTestFunction x‖ ≤ 1 := v.norm_le_one x hx
      have hsq_le : ‖v.toTestFunction x‖ ^ 2 ≤ 1 := by
        nlinarith [hnormle, norm_nonneg (v.toTestFunction x)]
      exact mul_le_of_le_one_right (by positivity : 0 ≤ ε / 2) hsq_le
    · exact Ω.2.measurableSet
  have hmono := MeasureTheory.integral_mono_ae
    (huberPenaltyIntegrable ε hε v)
    (MeasureTheory.integrable_const (ε / 2))
    hbound
  simpa [MeasureTheory.integral_const, MeasureTheory.measureReal_def, mul_comm] using hmono

/-- On a finite-measure domain, the smooth norm approximation with positive parameter `β`
is at least total variation and at most total variation plus `β * Vol(Ω)`. -/
lemma smoothNormApproxTotalVariation_orderBounds
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ)
    (hβ : 0 < β)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    totalVariation f ≤ J_β β f ∧
      J_β β f ≤ totalVariation f + (((β * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal) := by
  constructor
  · -- Compare each divergence pairing with the `J_β` witness given by the negated test field.
    refine totalVariation_le_of_forall_admissibleDivergencePairing_le f ?_
    intro v
    rw [smoothNormApproxTotalVariation_def]
    have hmono :
        ∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω ≤
          ∫ x, f x * admissibleDivergence v x +
            β * Real.sqrt (1 - ‖v.negate.toTestFunction x‖ ^ 2) ∂domainMeasure Ω := by
      have hleft :
          MeasureTheory.Integrable
            (fun x ↦ f x * admissibleDivergence v x) (domainMeasure Ω) :=
        integrable_mul_admissibleDivergence f v
      have hright := smoothNormPenalty_integrable β hβ v.negate
      refine MeasureTheory.integral_mono_ae hleft (hleft.add hright) ?_
      filter_upwards [smoothPenalty_nonneg_ae β hβ v.negate] with x hx
      linarith
    have hwitness_eq :
        (((∫ x, f x * admissibleDivergence v x +
            β * Real.sqrt (1 - ‖v.negate.toTestFunction x‖ ^ 2)
          ∂domainMeasure Ω) : ℝ) : EReal) =
          (((∫ x, (-(f x)) * admissibleDivergence v.negate x +
              β * Real.sqrt (1 - ‖v.negate.toTestFunction x‖ ^ 2)
            ∂domainMeasure Ω) : ℝ) : EReal) := by
      -- Moving the sign to the test field gives the same pointwise integrand.
      congr 1
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      simp [admissibleDivergence_negate, mul_comm]
    calc
      (admissibleDivergencePairing f v : EReal)
          = (((∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω) : ℝ) : EReal) := by
              rw [admissibleDivergencePairing_def]
      _ ≤ (((∫ x, f x * admissibleDivergence v x +
            β * Real.sqrt (1 - ‖v.negate.toTestFunction x‖ ^ 2)
          ∂domainMeasure Ω) : ℝ) : EReal) := by
              exact_mod_cast hmono
      _ = (((∫ x, (-(f x)) * admissibleDivergence v.negate x +
            β * Real.sqrt (1 - ‖v.negate.toTestFunction x‖ ^ 2)
          ∂domainMeasure Ω) : ℝ) : EReal) := hwitness_eq
      _ ≤ sSup (Set.range fun u : AdmissibleTestField Ω ↦
            (((∫ x, (-(f x)) * admissibleDivergence u x +
                    β * Real.sqrt (1 - ‖u.toTestFunction x‖ ^ 2)
                  ∂domainMeasure Ω) : ℝ) : EReal)) := by
              exact le_sSup ⟨v.negate, rfl⟩
  · -- Split the defining integral and bound the pairing and penalty terms separately.
    rw [smoothNormApproxTotalVariation_def]
    refine sSup_le ?_
    rintro _ ⟨v, rfl⟩
    calc
      (((∫ x, (-(f x)) * admissibleDivergence v x +
              β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
            ∂domainMeasure Ω) : ℝ) : EReal)
          = (((∫ x, (-(f x)) * admissibleDivergence v x ∂domainMeasure Ω) : ℝ) : EReal) +
              (((∫ x, β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
                  ∂domainMeasure Ω) : ℝ) : EReal) := by
              have hleft₀ :
                  MeasureTheory.Integrable
                    (fun x ↦ ((-f) x) * admissibleDivergence v x) (domainMeasure Ω) :=
                integrable_mul_admissibleDivergence (-f) v
              have hleft :
                  MeasureTheory.Integrable
                    (fun x ↦ (-(f x)) * admissibleDivergence v x) (domainMeasure Ω) := by
                refine hleft₀.congr ?_
                filter_upwards [MeasureTheory.Lp.coeFn_neg f] with x hx
                rw [hx]
                simp [neg_mul]
              have hright := smoothNormPenalty_integrable β hβ v
              rw [MeasureTheory.integral_add hleft hright]
              norm_num
      _ = (admissibleDivergencePairing f v.negate : EReal) +
            (((∫ x, β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
                ∂domainMeasure Ω) : ℝ) : EReal) := by
              rw [integral_neg_mul_admissibleDivergence]
      _ ≤ totalVariation f + (((β * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal) := by
              exact add_le_add
                (admissibleDivergencePairing_le_totalVariation f v.negate)
                (by exact_mod_cast smoothPenaltyIntegral_le_volume β hβ v)

/-- On a finite-measure domain, the Huber approximation with positive parameter `ε` is at
most total variation and at least total variation minus `(ε / 2) * Vol(Ω)`. -/
lemma huberApproxTotalVariation_orderBounds
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (ε : ℝ)
    (hε : 0 < ε)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    totalVariation f -
        (((((ε / 2) * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal)) ≤
      J_ε ε f ∧
      J_ε ε f ≤ totalVariation f := by
  let err : EReal := (((ε / 2) * (domainMeasure Ω Set.univ).toReal : ℝ) : EReal)
  constructor
  · -- First prove the additive version `TV ≤ J_ε + ((ε / 2)Vol(Ω))`, then rewrite it back.
    have hadd :
        totalVariation f ≤
          J_ε ε f + err := by
      refine totalVariation_le_of_forall_admissibleDivergencePairing_le f ?_
      intro v
      rw [huberApproxTotalVariation_def]
      have hpair₀ :
          MeasureTheory.Integrable
            (fun x ↦ ((-f) x) * admissibleDivergence v.negate x) (domainMeasure Ω) :=
        integrable_mul_admissibleDivergence (-f) v.negate
      have hpair :
          MeasureTheory.Integrable
            (fun x ↦ (-(f x)) * admissibleDivergence v.negate x) (domainMeasure Ω) := by
        -- Normalize the negated `Lp` representative to the pointwise spelling used in the
        -- witness integrand.
        refine hpair₀.congr ?_
        filter_upwards [MeasureTheory.Lp.coeFn_neg f] with x hx
        rw [hx]
        simp
      have hwitness :
          MeasureTheory.Integrable
            (fun x ↦
              (-(f x)) * admissibleDivergence v.negate x -
                (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2) (domainMeasure Ω) :=
        hpair.sub (huberPenaltyIntegrable ε hε v.negate)
      have hdecomp :
          (admissibleDivergencePairing f v : EReal) =
            (((∫ x, (-(f x)) * admissibleDivergence v.negate x -
                    (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                  ∂domainMeasure Ω) : ℝ) : EReal) +
              (((∫ x, (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                    ∂domainMeasure Ω) : ℝ) : EReal) := by
        -- Split the pairing into the `J_ε` witness term plus the Huber penalty remainder.
        rw [admissibleDivergencePairing_def]
        calc
          (((∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω) : ℝ) : EReal)
              = (((∫ x,
                    ((-(f x)) * admissibleDivergence v.negate x -
                        (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2) +
                      (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                  ∂domainMeasure Ω) : ℝ) : EReal) := by
                    congr 1
                    refine MeasureTheory.integral_congr_ae ?_
                    filter_upwards with x
                    simp [admissibleDivergence_negate, sub_eq_add_neg, add_assoc, mul_comm]
          _ = (((∫ x, (-(f x)) * admissibleDivergence v.negate x -
                    (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                  ∂domainMeasure Ω) : ℝ) : EReal) +
                (((∫ x, (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                    ∂domainMeasure Ω) : ℝ) : EReal) := by
                    rw [MeasureTheory.integral_add hwitness (huberPenaltyIntegrable ε hε v.negate)]
                    norm_num
      calc
        (admissibleDivergencePairing f v : EReal)
            = (((∫ x, (-(f x)) * admissibleDivergence v.negate x -
                    (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                  ∂domainMeasure Ω) : ℝ) : EReal) +
                (((∫ x, (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                    ∂domainMeasure Ω) : ℝ) : EReal) := hdecomp
        _ ≤ sSup (Set.range fun u : AdmissibleTestField Ω ↦
              (((∫ x, (-(f x)) * admissibleDivergence u x -
                      (ε / 2) * ‖u.toTestFunction x‖ ^ 2
                    ∂domainMeasure Ω) : ℝ) : EReal)) + err := by
              have hwitness_le :
                  (((∫ x, (-(f x)) * admissibleDivergence v.negate x -
                          (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                        ∂domainMeasure Ω) : ℝ) : EReal) ≤
                    sSup (Set.range fun u : AdmissibleTestField Ω ↦
                      (((∫ x, (-(f x)) * admissibleDivergence u x -
                              (ε / 2) * ‖u.toTestFunction x‖ ^ 2
                            ∂domainMeasure Ω) : ℝ) : EReal)) := by
                exact le_sSup
                  (s := Set.range fun u : AdmissibleTestField Ω ↦
                    (((∫ x, (-(f x)) * admissibleDivergence u x -
                            (ε / 2) * ‖u.toTestFunction x‖ ^ 2
                          ∂domainMeasure Ω) : ℝ) : EReal))
                  ⟨v.negate, rfl⟩
              have hpen :
                  (((∫ x, (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                        ∂domainMeasure Ω) : ℝ) : EReal) ≤ err := by
                simpa [err] using
                  (show
                    (((∫ x, (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                          ∂domainMeasure Ω) : ℝ) : EReal) ≤
                      (((((ε / 2) * (domainMeasure Ω Set.univ).toReal) : ℝ) : EReal)) by
                      exact_mod_cast huberPenaltyIntegral_le_volume ε hε v.negate)
              have hsum :
                  (((∫ x, (-(f x)) * admissibleDivergence v.negate x -
                          (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                        ∂domainMeasure Ω) : ℝ) : EReal) +
                    (((∫ x, (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                          ∂domainMeasure Ω) : ℝ) : EReal) ≤
                      sSup (Set.range fun u : AdmissibleTestField Ω ↦
                        (((∫ x, (-(f x)) * admissibleDivergence u x -
                                (ε / 2) * ‖u.toTestFunction x‖ ^ 2
                              ∂domainMeasure Ω) : ℝ) : EReal)) + err :=
                add_le_add hwitness_le hpen
              calc
                (((∫ x, (-(f x)) * admissibleDivergence v.negate x -
                        (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                      ∂domainMeasure Ω) : ℝ) : EReal) +
                    (((∫ x, (ε / 2) * ‖v.negate.toTestFunction x‖ ^ 2
                          ∂domainMeasure Ω) : ℝ) : EReal)
                    ≤ sSup (Set.range fun u : AdmissibleTestField Ω ↦
                      (((∫ x, (-(f x)) * admissibleDivergence u x -
                              (ε / 2) * ‖u.toTestFunction x‖ ^ 2
                            ∂domainMeasure Ω) : ℝ) : EReal)) + err := hsum
                _ ≤ sSup (Set.range fun u : AdmissibleTestField Ω ↦
                      (((∫ x, (-(f x)) * admissibleDivergence u x -
                              (ε / 2) * ‖u.toTestFunction x‖ ^ 2
                            ∂domainMeasure Ω) : ℝ) : EReal)) + err := by
                      exact le_rfl
    -- Convert the additive window back to the textbook subtraction form.
    have herr_bot : err ≠ ⊥ := by
      simpa [err, EReal.coe_mul] using
        (EReal.coe_ne_bot ((ε / 2) * (domainMeasure Ω Set.univ).toReal))
    have herr_top : err ≠ ⊤ := by
      simpa [err, EReal.coe_mul] using
        (EReal.coe_ne_top ((ε / 2) * (domainMeasure Ω Set.univ).toReal))
    simpa [err] using
      (EReal.sub_le_iff_le_add (Or.inl herr_bot) (Or.inl herr_top)).2 hadd
  · -- Bound each Huber witness above by the unpenalized total-variation pairing.
    rw [huberApproxTotalVariation_def]
    refine sSup_le ?_
    rintro _ ⟨v, rfl⟩
    have hpair₀ :
        MeasureTheory.Integrable
          (fun x ↦ ((-f) x) * admissibleDivergence v x) (domainMeasure Ω) :=
      integrable_mul_admissibleDivergence (-f) v
    have hpair :
        MeasureTheory.Integrable
          (fun x ↦ (-(f x)) * admissibleDivergence v x) (domainMeasure Ω) := by
      -- Normalize the negated `Lp` representative to the pointwise spelling used here.
      refine hpair₀.congr ?_
      filter_upwards [MeasureTheory.Lp.coeFn_neg f] with x hx
      rw [hx]
      simp
    have hmono :
        ∫ x, (-(f x)) * admissibleDivergence v x -
            (ε / 2) * ‖v.toTestFunction x‖ ^ 2 ∂domainMeasure Ω ≤
          ∫ x, (-(f x)) * admissibleDivergence v x ∂domainMeasure Ω := by
      -- The Huber penalty is nonnegative, so subtracting it can only decrease the witness.
      refine MeasureTheory.integral_mono_ae
        (hpair.sub (huberPenaltyIntegrable ε hε v))
        hpair ?_
      filter_upwards [huberPenalty_nonneg_ae ε hε v] with x hx
      linarith
    calc
      (((∫ x, (-(f x)) * admissibleDivergence v x -
              (ε / 2) * ‖v.toTestFunction x‖ ^ 2
            ∂domainMeasure Ω) : ℝ) : EReal)
          ≤ (((∫ x, (-(f x)) * admissibleDivergence v x
                ∂domainMeasure Ω) : ℝ) : EReal) := by
              exact_mod_cast hmono
      _ = (admissibleDivergencePairing f v.negate : EReal) := by
            rw [integral_neg_mul_admissibleDivergence]
      _ ≤ totalVariation f := admissibleDivergencePairing_le_totalVariation f v.negate

/-- The dual approximation is the indexed supremum of the penalized divergence integrals
over admissible test fields. -/
lemma approximateTotalVariation_eq_iSup
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (φStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    approximateTotalVariation φStar f =
      ⨆ v : AdmissibleTestField Ω,
        (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
              ∂domainMeasure Ω) : ℝ) : EReal) := by
  rw [approximateTotalVariation_def, sSup_range]

/-- A continuous penalty vanishing at zero is integrable when composed with an admissible
test field. -/
private lemma approximatePenalty_integrable
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φStar)
    (hφ0 : φStar 0 = 0)
    (v : AdmissibleTestField Ω) :
    MeasureTheory.Integrable (fun x ↦ φStar (v.toTestFunction x)) (domainMeasure Ω) := by
  -- The composite stays compactly supported because `φStar` vanishes at the origin.
  have hμ :
      domainMeasure Ω =
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
          (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa [domainMeasure_def] using
      congrArg
        (fun μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) ↦
          μ.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (EuclideanSpace.euclideanHausdorffMeasure_eq_volume d)
  rw [hμ]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ φStar (v.toTestFunction x) :=
    hφ.comp v.toTestFunction.continuous
  have hlocal :
      MeasureTheory.LocallyIntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦ φStar (v.toTestFunction x))
        (Ω : Set (EuclideanSpace ℝ (Fin d)))
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
          (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    exact hcont.continuousOn.locallyIntegrableOn Ω.2.measurableSet
  have hOn :
      MeasureTheory.IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦ φStar (v.toTestFunction x))
        (tsupport v.toTestFunction)
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).restrict
          (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hlocal.integrableOn_compact_subset v.toTestFunction.tsupport_subset
      v.toTestFunction.hasCompactSupport.isCompact
  have hsupp :
      Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦ φStar (v.toTestFunction x)) ⊆
        tsupport v.toTestFunction := by
    exact (Function.support_comp_subset hφ0 v.toTestFunction).trans subset_closure
  exact (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp).mp hOn

/-- For a continuous penalty vanishing at zero, the fixed-field integral is the negative
divergence pairing minus the integral of the penalty. -/
lemma approximateTotalVariation_fixedField_eq
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φStar)
    (hφ0 : φStar 0 = 0)
    (v : AdmissibleTestField Ω)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    ((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
          ∂domainMeasure Ω) : ℝ) =
      -admissibleDivergencePairingL1CLM v f -
        ∫ x, φStar (v.toTestFunction x) ∂domainMeasure Ω := by
  -- Split the witness into the negated pairing term and the fixed penalty constant.
  have hpair :
      MeasureTheory.Integrable (fun x ↦ f x * admissibleDivergence v x) (domainMeasure Ω) :=
    integrable_mul_admissibleDivergence f v
  have hnegPair :
      MeasureTheory.Integrable (fun x ↦ (-(f x)) * admissibleDivergence v x) (domainMeasure Ω) := by
    refine hpair.neg.congr ?_
    filter_upwards with x
    simp [neg_mul]
  have hpen : MeasureTheory.Integrable (fun x ↦ φStar (v.toTestFunction x)) (domainMeasure Ω) :=
    approximatePenalty_integrable hφ hφ0 v
  have hpairEq :
      (∫ x, (-(f x)) * admissibleDivergence v x ∂domainMeasure Ω) =
        -admissibleDivergencePairingL1CLM v f := by
    calc
      (∫ x, (-(f x)) * admissibleDivergence v x ∂domainMeasure Ω)
          = ∫ x, -(f x * admissibleDivergence v x) ∂domainMeasure Ω := by
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards with x
              simp [neg_mul]
      _ = -∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω := by
            simpa using MeasureTheory.integral_neg
              (fun x : EuclideanSpace ℝ (Fin d) ↦ f x * admissibleDivergence v x)
      _ = -admissibleDivergencePairingL1CLM v f := by
            have hpairIntegral :
                (∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω) =
                  admissibleDivergencePairingL1CLM v f := by
              rw [← admissibleDivergencePairing_def,
                ← admissibleDivergencePairingL1CLM_apply]
            rw [hpairIntegral]
  rw [MeasureTheory.integral_sub hnegPair hpen, hpairEq]

/-- For a continuous penalty vanishing at zero, the fixed-field integral is affine in the
input, with the equality cast into `EReal`. -/
private lemma approximateTotalVariation_integrand_convexCombination
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φStar)
    (hφ0 : φStar 0 = 0)
    (v : AdmissibleTestField Ω)
    {f g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {a b : ℝ}
    (hab : a + b = 1) :
    (((∫ x, (-((a • f + b • g) x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
          ∂domainMeasure Ω) : ℝ) : EReal) =
      (a : EReal) *
          (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
                ∂domainMeasure Ω) : ℝ) : EReal) +
        (b : EReal) *
          (((∫ x, (-(g x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
                ∂domainMeasure Ω) : ℝ) : EReal) := by
  -- Rewrite each witness as an affine functional of `f` plus the fixed penalty constant.
  let C : ℝ := ∫ x, φStar (v.toTestFunction x) ∂domainMeasure Ω
  have hlin :
      admissibleDivergencePairingL1CLM v (a • f + b • g) =
        a * admissibleDivergencePairingL1CLM v f + b * admissibleDivergencePairingL1CLM v g := by
    simp
  have hreal :
      -admissibleDivergencePairingL1CLM v (a • f + b • g) - C =
        a * (-admissibleDivergencePairingL1CLM v f - C) +
          b * (-admissibleDivergencePairingL1CLM v g - C) := by
    rw [hlin]
    calc
      -(a * admissibleDivergencePairingL1CLM v f + b * admissibleDivergencePairingL1CLM v g) - C
          = -(a * admissibleDivergencePairingL1CLM v f + b * admissibleDivergencePairingL1CLM v g) -
              (a + b) * C := by rw [hab, one_mul]
      _ = a * (-admissibleDivergencePairingL1CLM v f - C) +
            b * (-admissibleDivergencePairingL1CLM v g - C) := by ring
  have hcombo :
      (((∫ x, (-((a • f + b • g) x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
            ∂domainMeasure Ω) : ℝ) : EReal) =
        (((a * (-admissibleDivergencePairingL1CLM v f - C) +
            b * (-admissibleDivergencePairingL1CLM v g - C) : ℝ) : EReal)) := by
    calc
      (((∫ x, (-((a • f + b • g) x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
            ∂domainMeasure Ω) : ℝ) : EReal)
          = (((-admissibleDivergencePairingL1CLM v (a • f + b • g) - C : ℝ) : EReal)) := by
              simpa [C] using congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal))
                (approximateTotalVariation_fixedField_eq hφ hφ0 v (a • f + b • g))
      _ = (((a * (-admissibleDivergencePairingL1CLM v f - C) +
              b * (-admissibleDivergencePairingL1CLM v g - C) : ℝ) : EReal)) := by
            exact congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal)) hreal
  have hf :
      (((-admissibleDivergencePairingL1CLM v f - C : ℝ) : EReal)) =
        (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
              ∂domainMeasure Ω) : ℝ) : EReal) := by
    symm
    simpa [C] using congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal))
      (approximateTotalVariation_fixedField_eq hφ hφ0 v f)
  have hg :
      (((-admissibleDivergencePairingL1CLM v g - C : ℝ) : EReal)) =
        (((∫ x, (-(g x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
              ∂domainMeasure Ω) : ℝ) : EReal) := by
    symm
    simpa [C] using congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal))
      (approximateTotalVariation_fixedField_eq hφ hφ0 v g)
  calc
    (((∫ x, (-((a • f + b • g) x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
          ∂domainMeasure Ω) : ℝ) : EReal)
        = (((a * (-admissibleDivergencePairingL1CLM v f - C) +
              b * (-admissibleDivergencePairingL1CLM v g - C) : ℝ) : EReal)) := hcombo
    _ = (a : EReal) * (((-admissibleDivergencePairingL1CLM v f - C : ℝ) : EReal)) +
          (b : EReal) * (((-admissibleDivergencePairingL1CLM v g - C : ℝ) : EReal)) := by
            simp
    _ = (a : EReal) *
          (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
                ∂domainMeasure Ω) : ℝ) : EReal) +
        (b : EReal) *
          (((∫ x, (-(g x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
                ∂domainMeasure Ω) : ℝ) : EReal) := by
            rw [hf, hg]

/-- A continuous dual penalty vanishing at zero gives the extended-real convexity inequality
for the total-variation approximation on `L¹(Ω)`. -/
lemma approximateTotalVariation_convex_of_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φStar)
    (hφ0 : φStar 0 = 0)
    {f g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a + b = 1) :
    approximateTotalVariation φStar (a • f + b • g) ≤
      (a : EReal) * approximateTotalVariation φStar f +
        (b : EReal) * approximateTotalVariation φStar g := by
  -- Compare the supremum witness-by-witness and use monotonicity of multiplication by
  -- nonnegative weights.
  rw [approximateTotalVariation_eq_iSup,
    approximateTotalVariation_eq_iSup,
    approximateTotalVariation_eq_iSup]
  refine iSup_le ?_
  intro v
  calc
    (((∫ x, (-((a • f + b • g) x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
          ∂domainMeasure Ω) : ℝ) : EReal)
        = (a : EReal) *
            (((∫ x, (-(f x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
                  ∂domainMeasure Ω) : ℝ) : EReal) +
          (b : EReal) *
            (((∫ x, (-(g x)) * admissibleDivergence v x - φStar (v.toTestFunction x)
                  ∂domainMeasure Ω) : ℝ) : EReal) :=
          approximateTotalVariation_integrand_convexCombination hφ hφ0 v hab
    _ ≤ (a : EReal) * (⨆ w : AdmissibleTestField Ω,
            (((∫ x, (-(f x)) * admissibleDivergence w x - φStar (w.toTestFunction x)
                  ∂domainMeasure Ω) : ℝ) : EReal)) +
          (b : EReal) * (⨆ w : AdmissibleTestField Ω,
            (((∫ x, (-(g x)) * admissibleDivergence w x - φStar (w.toTestFunction x)
                  ∂domainMeasure Ω) : ℝ) : EReal)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (le_iSup (fun w : AdmissibleTestField Ω ↦
                (((∫ x, (-(f x)) * admissibleDivergence w x - φStar (w.toTestFunction x)
                      ∂domainMeasure Ω) : ℝ) : EReal)) v) (by exact_mod_cast ha)
            · exact mul_le_mul_of_nonneg_left (le_iSup (fun w : AdmissibleTestField Ω ↦
                (((∫ x, (-(g x)) * admissibleDivergence w x - φStar (w.toTestFunction x)
                      ∂domainMeasure Ω) : ℝ) : EReal)) v) (by exact_mod_cast hb)

/-- On a finite-measure domain and for positive `β`, the fixed-field smooth approximation
integral is the negative divergence pairing plus the integrated square-root penalty. -/
lemma smoothNormApproxTotalVariation_fixedField_eq
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ)
    (hβ : 0 < β)
    (v : AdmissibleTestField Ω)
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    ((∫ x, (-(f x)) * admissibleDivergence v x +
          β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
        ∂domainMeasure Ω) : ℝ) =
      -admissibleDivergencePairingL1CLM v f +
        ∫ x, β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) ∂domainMeasure Ω := by
  -- The smooth witness differs from the fixed divergence pairing only by its constant penalty
  -- contribution.
  have hpair :
      MeasureTheory.Integrable (fun x ↦ f x * admissibleDivergence v x) (domainMeasure Ω) :=
    integrable_mul_admissibleDivergence f v
  have hnegPair :
      MeasureTheory.Integrable (fun x ↦ (-(f x)) * admissibleDivergence v x) (domainMeasure Ω) := by
    refine hpair.neg.congr ?_
    filter_upwards with x
    simp [neg_mul]
  have hpen :
      MeasureTheory.Integrable
        (fun x ↦ β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2))
        (domainMeasure Ω) :=
    smoothNormPenalty_integrable β hβ v
  have hpairEq :
      (∫ x, (-(f x)) * admissibleDivergence v x ∂domainMeasure Ω) =
        -admissibleDivergencePairingL1CLM v f := by
    calc
      (∫ x, (-(f x)) * admissibleDivergence v x ∂domainMeasure Ω)
          = ∫ x, -(f x * admissibleDivergence v x) ∂domainMeasure Ω := by
              refine MeasureTheory.integral_congr_ae ?_
              filter_upwards with x
              simp [neg_mul]
      _ = -∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω := by
            simpa using MeasureTheory.integral_neg
              (fun x : EuclideanSpace ℝ (Fin d) ↦ f x * admissibleDivergence v x)
      _ = -admissibleDivergencePairingL1CLM v f := by
            have hpairIntegral :
                (∫ x, f x * admissibleDivergence v x ∂domainMeasure Ω) =
                  admissibleDivergencePairingL1CLM v f := by
              rw [← admissibleDivergencePairing_def,
                ← admissibleDivergencePairingL1CLM_apply]
            rw [hpairIntegral]
  rw [MeasureTheory.integral_add hnegPair hpen, hpairEq]

/-- For positive `β` on a finite-measure domain, the smooth approximation `J_β` satisfies
the extended-real convexity inequality on `L¹(Ω)`. -/
theorem smoothNormApproxTotalVariation_convex
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (β : ℝ)
    (hβ : 0 < β)
    {f g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a + b = 1) :
    J_β β (a • f + b • g) ≤ (a : EReal) * J_β β f + (b : EReal) * J_β β g := by
  -- the smooth penalty does not vanish at `0`, so we compare the fixed-field
  -- witnesses directly using the finite-measure penalty integral.
  rw [smoothNormApproxTotalVariation_def, smoothNormApproxTotalVariation_def,
    smoothNormApproxTotalVariation_def]
  refine sSup_le ?_
  rintro _ ⟨v, rfl⟩
  let C : ℝ := ∫ x, β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2) ∂domainMeasure Ω
  have hlin :
      admissibleDivergencePairingL1CLM v (a • f + b • g) =
        a * admissibleDivergencePairingL1CLM v f + b * admissibleDivergencePairingL1CLM v g := by
    simp
  have hreal :
      -admissibleDivergencePairingL1CLM v (a • f + b • g) + C =
        a * (-admissibleDivergencePairingL1CLM v f + C) +
          b * (-admissibleDivergencePairingL1CLM v g + C) := by
    rw [hlin]
    calc
      -(a * admissibleDivergencePairingL1CLM v f + b * admissibleDivergencePairingL1CLM v g) + C
          = -(a * admissibleDivergencePairingL1CLM v f + b * admissibleDivergencePairingL1CLM v g) +
              (a + b) * C := by rw [hab, one_mul]
      _ = a * (-admissibleDivergencePairingL1CLM v f + C) +
            b * (-admissibleDivergencePairingL1CLM v g + C) := by ring
  have hf :
      (((-admissibleDivergencePairingL1CLM v f + C : ℝ) : EReal)) =
        (((∫ x, (-(f x)) * admissibleDivergence v x +
              β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
            ∂domainMeasure Ω) : ℝ) : EReal) := by
    symm
    simpa [C] using congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal))
      (smoothNormApproxTotalVariation_fixedField_eq β hβ v f)
  have hg :
      (((-admissibleDivergencePairingL1CLM v g + C : ℝ) : EReal)) =
        (((∫ x, (-(g x)) * admissibleDivergence v x +
              β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
            ∂domainMeasure Ω) : ℝ) : EReal) := by
    symm
    simpa [C] using congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal))
      (smoothNormApproxTotalVariation_fixedField_eq β hβ v g)
  calc
    (((∫ x, (-((a • f + b • g) x)) * admissibleDivergence v x +
            β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
          ∂domainMeasure Ω) : ℝ) : EReal)
        = (((-admissibleDivergencePairingL1CLM v (a • f + b • g) + C : ℝ) : EReal)) := by
            simpa [C] using congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal))
              (smoothNormApproxTotalVariation_fixedField_eq β hβ v (a • f + b • g))
    _ = (((a * (-admissibleDivergencePairingL1CLM v f + C) +
            b * (-admissibleDivergencePairingL1CLM v g + C) : ℝ) : EReal)) := by
          exact congrArg (fun t : ℝ ↦ ((t : ℝ) : EReal)) hreal
    _ = (a : EReal) * (((-admissibleDivergencePairingL1CLM v f + C : ℝ) : EReal)) +
          (b : EReal) * (((-admissibleDivergencePairingL1CLM v g + C : ℝ) : EReal)) := by
            simp
    _ = (a : EReal) *
          (((∫ x, (-(f x)) * admissibleDivergence v x +
                β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
              ∂domainMeasure Ω) : ℝ) : EReal) +
        (b : EReal) *
          (((∫ x, (-(g x)) * admissibleDivergence v x +
                β * Real.sqrt (1 - ‖v.toTestFunction x‖ ^ 2)
              ∂domainMeasure Ω) : ℝ) : EReal) := by
            rw [hf, hg]
    _ ≤ (a : EReal) *
          sSup (Set.range fun w : AdmissibleTestField Ω ↦
            (((∫ x, (-(f x)) * admissibleDivergence w x +
                    β * Real.sqrt (1 - ‖w.toTestFunction x‖ ^ 2)
                  ∂domainMeasure Ω) : ℝ) : EReal)) +
        (b : EReal) *
          sSup (Set.range fun w : AdmissibleTestField Ω ↦
            (((∫ x, (-(g x)) * admissibleDivergence w x +
                    β * Real.sqrt (1 - ‖w.toTestFunction x‖ ^ 2)
                  ∂domainMeasure Ω) : ℝ) : EReal)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left
                (le_sSup (s := Set.range fun w : AdmissibleTestField Ω ↦
                  (((∫ x, (-(f x)) * admissibleDivergence w x +
                          β * Real.sqrt (1 - ‖w.toTestFunction x‖ ^ 2)
                        ∂domainMeasure Ω) : ℝ) : EReal)) ⟨v, rfl⟩)
                (by exact_mod_cast ha)
            · exact mul_le_mul_of_nonneg_left
                (le_sSup (s := Set.range fun w : AdmissibleTestField Ω ↦
                  (((∫ x, (-(g x)) * admissibleDivergence w x +
                          β * Real.sqrt (1 - ‖w.toTestFunction x‖ ^ 2)
                        ∂domainMeasure Ω) : ℝ) : EReal)) ⟨v, rfl⟩)
                (by exact_mod_cast hb)

/-- For positive `ε`, the Huber approximation `J_ε` satisfies the extended-real convexity
inequality on `L¹(Ω)`. -/
theorem huberApproxTotalVariation_convex
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ)
    (_hε : 0 < ε)
    {f g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {a b : ℝ}
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hab : a + b = 1) :
    J_ε ε (a • f + b • g) ≤ (a : EReal) * J_ε ε f + (b : EReal) * J_ε ε g := by
  -- The Huber penalty vanishes at `0`, so the generic zero-at-zero convexity lemma applies.
  have hφ : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (ε / 2) * ‖y‖ ^ 2) := by
    continuity
  have hφ0 : (fun y : EuclideanSpace ℝ (Fin d) ↦ (ε / 2) * ‖y‖ ^ 2) 0 = 0 := by
    simp
  simpa [huberApproxTotalVariation_eq_approximateTotalVariation] using
    approximateTotalVariation_convex_of_zero (Ω := Ω) hφ hφ0
      (f := f) (g := g) ha hb hab

end VariationalRegularization
