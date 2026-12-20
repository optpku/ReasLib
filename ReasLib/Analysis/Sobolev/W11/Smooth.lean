/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Sobolev.W11
public import ReasLib.Analysis.Calculus.Gradient.Integrability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import ReasLib.Analysis.Distribution.AdmissiblePairing
import ReasLib.MeasureTheory.Integral.EuclideanDivergence

/-!
# Compactly supported C¹ scalars in W¹,¹

A compactly supported C¹ scalar on an open Euclidean domain has a Sobolev realization
with the classical gradient as its weak gradient, by integration by parts.
-/

public section

open scoped ContDiff

namespace VariationalRegularization

variable {d : ℕ}

/-- A C¹ scalar whose compact support lies inside `Ω` defines a `W¹,¹(Ω)` element.
Its scalar coordinate is the L¹ class of the original function, and the integral of its weak
gradient norm equals the integral of the norm of its Fréchet derivative. -/
theorem W11.exists_of_contDiff_hasCompactSupport
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_smooth : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subset : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ w : W¹,¹(Ω),
      w.toL1 =
        MeasureTheory.MemLp.toLp φ
          (hφ_smooth.continuous.memLp_of_hasCompactSupport (μ := domainMeasure Ω) hφ_compact) ∧
      ∫ x, ‖w.weakGradient x‖ ∂domainMeasure Ω =
        ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω := by
  let toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) :=
    MeasureTheory.MemLp.toLp φ
      (hφ_smooth.continuous.memLp_of_hasCompactSupport (μ := domainMeasure Ω) hφ_compact)
  let grad := gradient φ
  have hgradMem :
      MeasureTheory.MemLp grad 1 (domainMeasure Ω) := by
    -- The Riesz-transported gradient is an `L¹` field by continuity and compact support.
    simpa [grad] using
      hφ_smooth.memLp_gradient (μ := domainMeasure Ω) hφ_compact
  let weakGradient : MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω) :=
    MeasureTheory.MemLp.toLp grad hgradMem
  have hPairing :
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing toL1 v =
          -∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω := by
    intro v
    let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ φ x • v.toTestFunction x
    let divψ := EuclideanSpace.divergence ψ
    have hψ_smooth : ContDiff ℝ 1 ψ := by
      -- The product field is `C¹` because both the scalar and vector factors are smooth.
      change ContDiff ℝ 1 (φ • ⇑v.toTestFunction)
      simpa [ψ] using hφ_smooth.smul v.toTestFunction.contDiff
    have hψ_compact : HasCompactSupport ψ := by
      -- Compact support is inherited from the scalar factor.
      change HasCompactSupport (φ • ⇑v.toTestFunction)
      simpa [ψ] using hφ_compact.smul_right (f' := v.toTestFunction)
    have hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      -- The product field still vanishes outside `Ω`.
      simpa [ψ] using (tsupport_smul_subset_left φ v.toTestFunction).trans hφ_subset
    have hdivψ_zero :
        ∫ x, divψ x ∂domainMeasure Ω = 0 := by
      -- The divergence vanishes off `Ω`, so the domain integral reduces to the ambient
      -- whole-space divergence theorem for compactly supported `C¹` fields.
      rw [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), divψ x ∂MeasureTheory.volume = 0
      calc
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), divψ x ∂MeasureTheory.volume
            = ∫ x, divψ x ∂MeasureTheory.volume := by
                refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_
                intro x hxΩ
                exact EuclideanSpace.divergence_eq_zero_of_notMem_tsupport (φ := ψ)
                  fun hxψ ↦ hxΩ (hψ_subset hxψ)
        _ = 0 := by
              simpa [divψ] using
                EuclideanSpace.integral_divergence_eq_zero ψ hψ_smooth hψ_compact
    have hdivψ_formula :
        ∀ x,
          divψ x =
            inner ℝ (grad x) (v.toTestFunction x) + φ x * admissibleDivergence v x := by
      intro x
      have hsum :
          ∀ i : Fin d,
            fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) i =
              (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) * v.toTestFunction x i +
                φ x * fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i := by
        intro i
        have hfd :
            fderiv ℝ ψ x =
              φ x • fderiv ℝ v.toTestFunction x + (fderiv ℝ φ x).smulRight (v.toTestFunction x) := by
          change
            fderiv ℝ (φ • ⇑v.toTestFunction) x =
              φ x • fderiv ℝ (⇑v.toTestFunction) x + (fderiv ℝ φ x).smulRight (v.toTestFunction x)
          simpa [add_comm] using
            fderiv_smul (c := φ) (f := v.toTestFunction)
              (hφ_smooth.contDiffAt.differentiableAt (by norm_num))
              (v.toTestFunction.contDiff.contDiffAt.differentiableAt (by norm_num))
        have happly :=
          congrArg
            (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
              L (EuclideanSpace.single i (1 : ℝ)) i)
            hfd
        calc
          ((fderiv ℝ ψ x) (EuclideanSpace.single i (1 : ℝ))) i
              = φ x * ((fderiv ℝ (⇑v.toTestFunction) x) (EuclideanSpace.single i (1 : ℝ))) i +
                  (v.toTestFunction x) i * (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) := by
                    simpa [add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
                      mul_comm, mul_left_comm, mul_assoc] using happly
          _ = (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) * v.toTestFunction x i +
                φ x * fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i := by
                ring
      have hinner_eval :
          inner ℝ (grad x) (v.toTestFunction x) =
            ∑ i : Fin d,
              (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) * v.toTestFunction x i := by
        have hsum_repr :
            ∑ i : Fin d, v.toTestFunction x i • EuclideanSpace.single i (1 : ℝ) =
              v.toTestFunction x := by
          simpa using
            (EuclideanSpace.basisFun (ι := Fin d) ℝ).sum_repr (v.toTestFunction x)
        calc
          inner ℝ (grad x) (v.toTestFunction x)
              = (fderiv ℝ φ x) (v.toTestFunction x) := by
                  simp [grad, gradient]
          _ = (fderiv ℝ φ x) (∑ i : Fin d, v.toTestFunction x i • EuclideanSpace.single i (1 : ℝ)) := by
                rw [hsum_repr]
          _ = ∑ i : Fin d, (fderiv ℝ φ x) (v.toTestFunction x i • EuclideanSpace.single i (1 : ℝ)) := by
                rw [map_sum]
          _ = ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) * v.toTestFunction x i := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [map_smul]
                ring
      have hdiv_v : admissibleDivergence v x = EuclideanSpace.divergence v.toTestFunction x := by
        rw [admissibleDivergence_def, EuclideanSpace.divergence_apply]
      calc
        divψ x = ∑ i : Fin d,
            ((fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) * v.toTestFunction x i +
              φ x * fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i) := by
                change EuclideanSpace.divergence ψ x = _
                rw [EuclideanSpace.divergence_apply]
                refine Finset.sum_congr rfl ?_
                intro i hi
                exact hsum i
        _ = (∑ i : Fin d,
            (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) * v.toTestFunction x i) +
              ∑ i : Fin d, φ x * fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i := by
                rw [Finset.sum_add_distrib]
        _ = inner ℝ (grad x) (v.toTestFunction x) + φ x * admissibleDivergence v x := by
              rw [hinner_eval, hdiv_v, EuclideanSpace.divergence_apply]
              simp [Finset.mul_sum, add_comm]
    have hpairInt :
        MeasureTheory.Integrable
          (fun x ↦ φ x * admissibleDivergence v x) (domainMeasure Ω) := by
      -- The scalar pairing density is continuous and compactly supported.
      have hcont :
          Continuous (fun x ↦ φ x * admissibleDivergence v x) :=
        hφ_smooth.continuous.mul (admissibleDivergenceContinuous v)
      have hcompact :
          HasCompactSupport (fun x ↦ φ x * admissibleDivergence v x) :=
        hφ_compact.mul_right
      simpa [MeasureTheory.memLp_one_iff_integrable] using
        (hcont.memLp_of_hasCompactSupport (μ := domainMeasure Ω) hcompact :
          MeasureTheory.MemLp (fun x ↦ φ x * admissibleDivergence v x) 1 (domainMeasure Ω))
    have hgradInt :
        MeasureTheory.Integrable grad (domainMeasure Ω) := by
      -- The vector gradient is in `L¹(domainMeasure Ω)` by the previous helper.
      simpa [MeasureTheory.memLp_one_iff_integrable] using hgradMem
    have hinnerInt :
        MeasureTheory.Integrable
          (fun x ↦ inner ℝ (grad x) (v.toTestFunction x)) (domainMeasure Ω) := by
      -- The signed pairing against an admissible field is integrable.
      exact
        (integrable_neg_inner_of_admissible (Ω := Ω) (g := grad) hgradInt v).neg.congr
          (Filter.Eventually.of_forall fun x ↦ by simp)
    have hdivψ_integral :
        ∫ x, inner ℝ (grad x) (v.toTestFunction x) + φ x * admissibleDivergence v x
            ∂domainMeasure Ω = 0 := by
      -- Rewrite the divergence integrand pointwise to the weak-gradient and pairing densities.
      calc
        ∫ x, inner ℝ (grad x) (v.toTestFunction x) + φ x * admissibleDivergence v x
            ∂domainMeasure Ω
            = ∫ x, divψ x ∂domainMeasure Ω := by
                refine MeasureTheory.integral_congr_ae ?_
                exact Filter.Eventually.of_forall fun x ↦ (hdivψ_formula x).symm
        _ = 0 := hdivψ_zero
    have hpair_repr :
        admissibleDivergencePairing toL1 v =
          ∫ x, φ x * admissibleDivergence v x ∂domainMeasure Ω := by
      -- The `L¹` representative stored in `toL1` is exactly the original scalar function `φ`.
      rw [admissibleDivergencePairing_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards
        [MeasureTheory.MemLp.coeFn_toLp
          (hφ_smooth.continuous.memLp_of_hasCompactSupport (μ := domainMeasure Ω) hφ_compact)] with x hx
      rw [hx]
    have hweak_repr :
        ∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω =
          ∫ x, inner ℝ (grad x) (v.toTestFunction x) ∂domainMeasure Ω := by
      -- The stored weak gradient in `weakGradient` is the original vector field `grad`.
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MeasureTheory.MemLp.coeFn_toLp hgradMem] with x hx
      rw [hx]
    have hsum_zero :
        ∫ x, inner ℝ (grad x) (v.toTestFunction x) ∂domainMeasure Ω +
            admissibleDivergencePairing toL1 v = 0 := by
      -- Separate the two integrable summands and rewrite the scalar pairing term.
      rw [hpair_repr, ← MeasureTheory.integral_add hinnerInt hpairInt]
      exact hdivψ_integral
    have hsum_zero' :
        ∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω +
            admissibleDivergencePairing toL1 v = 0 := by
      rw [hweak_repr]
      exact hsum_zero
    linarith
  refine ⟨W11.ofLp toL1 weakGradient hPairing, ?_, ?_⟩
  · -- The constructed Sobolev element stores the original scalar in its `L¹` coordinate.
    exact W11.ofLp_toL1 toL1 weakGradient hPairing
  · -- The weak-gradient norm integral is unchanged by the `Lp` packaging and by the Riesz
    -- transport from Fréchet derivatives to Euclidean gradients.
    calc
      ∫ x, ‖(W11.ofLp toL1 weakGradient hPairing).weakGradient x‖ ∂domainMeasure Ω
          = ∫ x, ‖weakGradient x‖ ∂domainMeasure Ω := by
              rw [W11.ofLp_weakGradient]
      _ = ∫ x, ‖grad x‖ ∂domainMeasure Ω := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards [MeasureTheory.MemLp.coeFn_toLp hgradMem] with x hx
            simp [weakGradient, grad, hx]
      _ = ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω := by
            exact MeasureTheory.integral_norm_gradient_eq_integral_norm_fderiv

end VariationalRegularization
