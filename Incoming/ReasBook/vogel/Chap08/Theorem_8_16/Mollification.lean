/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReasLib.Analysis.Convolution.Euclidean
public import ReasLib.Analysis.Distribution.AdmissibleDivergence.Basic
public import ReasLib.Analysis.Distribution.BoundedVariation.Extension
public import ReasLib.Analysis.Distribution.BoundedVariation.Mollification
public import ReasLib.MeasureTheory.Measure.EuclideanDomain
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Whole-space BV mollification in Vogel

The checks record the Euclidean convolution and BV estimates for mollification.
The forwarding theorems preserve the statements used in the approximation and compactness arguments.
-/

public section

open MeasureTheory
open scoped Convolution

namespace VariationalRegularization

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.Mollification
A nonnegative normalized kernel supported in a radius-`r` ball approximates
a compactly supported ambient BV function in `L¹` with error at most `r * ‖u‖`.
-/
#check (_root_.VariationalRegularization.BV.integral_norm_sub_convolution_le :
  ∀ {d : ℕ} (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin d))} (_hK : IsCompact K)
    (_hs : ∀ᵐ x ∂volume, x ∉ K → u.toL1 x = 0)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (_hc : HasCompactSupport ρ) (_hρ : ContDiff ℝ 1 ρ)
    (_hρ0 : ∀ x, 0 ≤ ρ x) (_hρ1 : ∫ x, ρ x = 1)
    {r : ℝ} (_hr : Function.support ρ ⊆ Metric.closedBall 0 r),
    (∫ x, ‖u.toL1 x - (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) ≤ r * ‖u‖)

#check (_root_.VariationalRegularization.domainMeasure_top_eq_volume :
  ∀ {d : ℕ},
    domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) = volume)

#check (_root_.VariationalRegularization.AdmissibleTestField.translate :
  ∀ {d : ℕ} (_v : AdmissibleTestField (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (_a : EuclideanSpace ℝ (Fin d)),
    AdmissibleTestField (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))

#check (_root_.VariationalRegularization.AdmissibleTestField.translate_apply :
  ∀ {d : ℕ} (v : AdmissibleTestField (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (a x : EuclideanSpace ℝ (Fin d)),
    (v.translate a).toTestFunction x = v.toTestFunction (x + a))

#check (_root_.VariationalRegularization.admissibleDivergence_translate :
  ∀ {d : ℕ} (v : AdmissibleTestField (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (a x : EuclideanSpace ℝ (Fin d)),
    admissibleDivergence (v.translate a) x = admissibleDivergence v (x + a))

#check (_root_.MeasureTheory.integral_convolution_mul_eq :
  ∀ {d : ℕ} {f ρ h : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hf : Integrable f) (_hρ : Integrable ρ) (_hh : Continuous h)
    (_hc : HasCompactSupport h),
    (∫ x, (ρ ⋆ f) x * h x) = ∫ z, ρ z * ∫ y, f y * h (y + z))

#check (_root_.MeasureTheory.integrable_mul_integral_mul_add :
  ∀ {d : ℕ} {f ρ h : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hf : Integrable f) (_hρ : Integrable ρ) (_hh : Continuous h)
    (_hc : HasCompactSupport h),
    Integrable (fun z ↦ ρ z * ∫ y, f y * h (y + z)))

#check (_root_.VariationalRegularization.toWholeSpaceL1 :
  ∀ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (_hf : Integrable f),
    Lp ℝ 1 (domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))))

#check (_root_.VariationalRegularization.toWholeSpaceL1_ae :
  ∀ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f),
    toWholeSpaceL1 f hf =ᵐ[volume] f)

#check (_root_.VariationalRegularization.BV.integrable_toL1_top :
  ∀ {d : ℕ} (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))),
    Integrable (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ))

#check (_root_.VariationalRegularization.BV.totalVariation_convolution_le :
  ∀ {d : ℕ} (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Integrable ρ) (_hρ0 : ∀ x, 0 ≤ ρ x) (_hρ1 : ∫ x, ρ x = 1),
    totalVariation (toWholeSpaceL1 (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ))
      (hρ.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (BV.integrable_toL1_top u))) ≤
      (‖u‖ : EReal))

#check (_root_.HasCompactSupport.convolution_of_ae_eq_zero_off_compact :
  ∀ {d : ℕ} {f ρ : EuclideanSpace ℝ (Fin d) → ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (_hc : HasCompactSupport ρ) (_hK : IsCompact K)
    (_hs : ∀ᵐ x ∂volume, x ∉ K → f x = 0),
    HasCompactSupport (ρ ⋆ f))

#check (_root_.VariationalRegularization.BV.integral_norm_fderiv_convolution_le :
  ∀ {d : ℕ} (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hc : HasCompactSupport ρ) (_hρ : ContDiff ℝ 1 ρ)
    (_hρ0 : ∀ x, 0 ≤ ρ x) (_hρ1 : ∫ x, ρ x = 1)
    (_hg : HasCompactSupport (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ))),
    (∫ x, ‖fderiv ℝ (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) ≤ ‖u‖)

#check (_root_.VariationalRegularization.BV.integral_norm_translate_sub_le :
  ∀ {d : ℕ} (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin d))} (_hK : IsCompact K)
    (_hs : ∀ᵐ x ∂volume, x ∉ K → u.toL1 x = 0) (a : EuclideanSpace ℝ (Fin d)),
    (∫ x, ‖u.toL1 (x + a) - u.toL1 x‖) ≤ ‖u‖ * ‖a‖)

namespace BVCompactness.Mollification

variable {d : ℕ}

lemma ambient_integrable (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) :
    Integrable (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  BV.integrable_toL1_top u

lemma convolution_hasCompactSupport {f ρ : EuclideanSpace ℝ (Fin d) → ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hc : HasCompactSupport ρ) (hK : IsCompact K)
    (hs : ∀ᵐ x ∂volume, x ∉ K → f x = 0) : HasCompactSupport (ρ ⋆ f) :=
  HasCompactSupport.convolution_of_ae_eq_zero_off_compact hc hK hs

lemma integral_norm_sub_convolution_le (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hs : ∀ᵐ x ∂volume, x ∉ K → u.toL1 x = 0)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1)
    {r : ℝ} (hr : Function.support ρ ⊆ Metric.closedBall 0 r) :
    (∫ x, ‖u.toL1 x - (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) ≤ r * ‖u‖ :=
  BV.integral_norm_sub_convolution_le u hK hs hc hρ hρ0 hρ1 hr

lemma convolution_integral_norm_fderiv_le (u : BV (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1)
    (hg : HasCompactSupport (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ))) :
    (∫ x, ‖fderiv ℝ (ρ ⋆ (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) x‖) ≤ ‖u‖ :=
  BV.integral_norm_fderiv_convolution_le u hc hρ hρ0 hρ1 hg

end BVCompactness.Mollification

end VariationalRegularization
