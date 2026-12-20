/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Fredholm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gaussian Fredholm blur on L²(0, 1)

Using Lebesgue measure restricted to the open unit interval, this module realizes the
Gaussian blur as a continuous linear operator on real L². Its values agree almost
everywhere with the Fredholm integral for the Gaussian difference kernel. Symmetry of
the kernel gives self-adjointness for every amplitude and width parameter.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 1.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Fredholm1D

/-- Lebesgue measure restricted to the open unit interval, used to model real `L²(0, 1)`. -/
@[expose] def unitIntervalMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private theorem unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  simp [unitIntervalMeasure, Real.volume_Ioo]

/-- Lebesgue measure restricted to the open unit interval has total mass one. -/
instance isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨unitIntervalMeasure_univ⟩

private theorem continuous_gaussianKernel (C γ : ℝ) : Continuous (gaussianKernel C γ) := by
  unfold gaussianKernel
  fun_prop

private theorem integrable_unitInterval (f : Lp ℝ 2 unitIntervalMeasure) :
    Integrable f unitIntervalMeasure :=
  (Lp.memLp f).integrable (by norm_num)

/-- On the open unit interval, the integral of the norm of an `L²` function is
bounded by its `L²` norm. -/
theorem integral_norm_unitInterval_le (f : Lp ℝ 2 unitIntervalMeasure) :
    (∫ t, ‖f t‖ ∂unitIntervalMeasure) ≤ ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := unitIntervalMeasure)
    (p := 1) (q := 2) (by norm_num) (Lp.aestronglyMeasurable f)
  rw [unitIntervalMeasure_univ, ENNReal.one_rpow, mul_one] at h
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h

/-- For each evaluation point `x`, the Gaussian kernel section multiplied by the
`L²(0, 1)` datum `f` is integrable on the open unit interval. -/
theorem integrable_gaussianSection (C γ x : ℝ) (f : Lp ℝ 2 unitIntervalMeasure) :
    Integrable (fun t ↦ gaussianKernel C γ (x - t) * f t) unitIntervalMeasure := by
  have hk : Continuous (fun t ↦ gaussianKernel C γ (x - t)) :=
    (continuous_gaussianKernel C γ).comp (continuous_const.sub continuous_id)
  refine ((integrable_unitInterval f).norm.const_mul |C|).mono'
    (hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_gaussianKernel_le C γ (x - t)) (norm_nonneg _)

/-- The pointwise Gaussian Fredholm blur of an `L²(0, 1)` datum. -/
@[expose] def gaussianBlurFunction (C γ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ :=
  fun x ↦ ∫ t, gaussianKernel C γ (x - t) * f t ∂unitIntervalMeasure

/-- The defining integral formula for `gaussianBlurFunction`. -/
theorem gaussianBlurFunction_apply (C γ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) (x : ℝ) :
    gaussianBlurFunction C γ f x =
      ∫ t, gaussianKernel C γ (x - t) * f t ∂unitIntervalMeasure := rfl

/-- At each real evaluation point, the Gaussian blur is bounded in norm by the
absolute amplitude times the `L¹` norm of the datum. -/
theorem norm_gaussianBlurFunction_le (C γ : ℝ)
    (f : Lp ℝ 2 unitIntervalMeasure) (x : ℝ) :
    ‖gaussianBlurFunction C γ f x‖ ≤ |C| * (∫ t, ‖f t‖ ∂unitIntervalMeasure) := by
  rw [gaussianBlurFunction_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ t, ‖gaussianKernel C γ (x - t) * f t‖ ∂unitIntervalMeasure) ≤
        ∫ t, |C| * ‖f t‖ ∂unitIntervalMeasure :=
      integral_mono ((integrable_gaussianSection C γ x f).norm)
        ((integrable_unitInterval f).norm.const_mul |C|) fun t ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_gaussianKernel_le C γ (x - t)) (norm_nonneg _)
    _ = |C| * (∫ t, ‖f t‖ ∂unitIntervalMeasure) := integral_const_mul _ _

private theorem norm_gaussianBlurFunction_le_l2 (C γ : ℝ)
    (f : Lp ℝ 2 unitIntervalMeasure) (x : ℝ) :
    ‖gaussianBlurFunction C γ f x‖ ≤ |C| * ‖f‖ :=
  (norm_gaussianBlurFunction_le C γ f x).trans
    (mul_le_mul_of_nonneg_left (integral_norm_unitInterval_le f) (abs_nonneg C))

private theorem continuous_gaussianDifference (C γ : ℝ) :
    Continuous (fun z : ℝ × ℝ ↦ gaussianKernel C γ (z.1 - z.2)) :=
  (continuous_gaussianKernel C γ).comp (continuous_fst.sub continuous_snd)

/-- The pointwise Gaussian blur of an `L²(0, 1)` datum belongs to `L²(0, 1)`. -/
theorem gaussianBlurFunction_memLp (C γ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    MeasureTheory.MemLp (gaussianBlurFunction C γ f) 2 unitIntervalMeasure := by
  have h : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ gaussianKernel C γ (z.1 - z.2) * f z.2)
      (unitIntervalMeasure.prod unitIntervalMeasure) :=
    (continuous_gaussianDifference C γ).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).comp_snd
  exact MemLp.of_bound h.integral_prod_right' (|C| * ‖f‖)
    (Filter.Eventually.of_forall (norm_gaussianBlurFunction_le_l2 C γ f))

/-- The `L²(0, 1)` Gaussian blur respects addition. -/
theorem gaussianBlurL2_map_add (C γ : ℝ)
    (f g : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    (gaussianBlurFunction_memLp C γ (f + g)).toLp (gaussianBlurFunction C γ (f + g)) =
      (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f) +
        (gaussianBlurFunction_memLp C γ g).toLp (gaussianBlurFunction C γ g) := by
  rw [← MemLp.toLp_add (hf := gaussianBlurFunction_memLp C γ f)
    (hg := gaussianBlurFunction_memLp C γ g)]
  apply MemLp.toLp_congr
  filter_upwards with x
  simp only [Pi.add_apply, gaussianBlurFunction_apply]
  rw [← integral_add (integrable_gaussianSection C γ x f)
    (integrable_gaussianSection C γ x g)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with t ht
  simp only [Pi.add_apply, ht, mul_add]

/-- The `L²(0, 1)` Gaussian blur commutes with scalar multiplication. -/
theorem gaussianBlurL2_map_smul (C γ a : ℝ)
    (f : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    (gaussianBlurFunction_memLp C γ (a • f)).toLp (gaussianBlurFunction C γ (a • f)) =
      a • (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f) := by
  rw [← MemLp.toLp_const_smul a (hf := gaussianBlurFunction_memLp C γ f)]
  apply MemLp.toLp_congr
  filter_upwards with x
  simp only [Pi.smul_apply, smul_eq_mul, gaussianBlurFunction_apply]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a f] with t ht
  simp only [ht, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The pointwise Gaussian blur induces a continuous `L²(0, 1)` operator. -/
theorem gaussianBlurL2_continuous (C γ : ℝ) :
    Continuous (fun f : MeasureTheory.Lp ℝ 2 unitIntervalMeasure ↦
      (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f)) := by
  let T : Lp ℝ 2 unitIntervalMeasure →ₗ[ℝ] Lp ℝ 2 unitIntervalMeasure :=
    { toFun := fun f ↦
        (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f)
      map_add' := gaussianBlurL2_map_add C γ
      map_smul' := gaussianBlurL2_map_smul C γ }
  have hT (f : Lp ℝ 2 unitIntervalMeasure) : ‖T f‖ ≤ |C| * ‖f‖ := by
    change ‖(gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f)‖ ≤ _
    rw [Lp.norm_toLp]
    have h := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := unitIntervalMeasure)
      (gaussianBlurFunction_memLp C γ f).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_gaussianBlurFunction_le_l2 C γ f))
    rw [unitIntervalMeasure_univ, ENNReal.one_rpow, one_mul] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
  exact (T.mkContinuous |C| hT).continuous

/-- The continuous linear Gaussian Fredholm blur operator on `L²(0, 1)`. -/
@[expose] def gaussianBlurL2 (C γ : ℝ) :
    MeasureTheory.Lp ℝ 2 unitIntervalMeasure →L[ℝ] MeasureTheory.Lp ℝ 2 unitIntervalMeasure :=
  { toLinearMap :=
      { toFun := fun f ↦
          (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f)
        map_add' := gaussianBlurL2_map_add C γ
        map_smul' := gaussianBlurL2_map_smul C γ }
    cont := gaussianBlurL2_continuous C γ }

/-- Applying `gaussianBlurL2` is the `Lp` class of `gaussianBlurFunction`. -/
theorem gaussianBlurL2_apply (C γ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    gaussianBlurL2 C γ f =
      (gaussianBlurFunction_memLp C γ f).toLp (gaussianBlurFunction C γ f) := rfl

/-- The pointwise Gaussian `L²(0, 1)` blur agrees with the Fredholm interval integral
for the difference kernel `gaussianKernel C γ`. -/
theorem gaussianBlurL2_realizesOperator (C γ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 unitIntervalMeasure) :
    gaussianBlurFunction C γ f = operator (gaussianKernel C γ) f := by
  funext x
  rw [gaussianBlurFunction_apply, operator_apply, intervalIntegral.integral_of_le zero_le_one]
  change (∫ t, gaussianKernel C γ (x - t) * f t
    ∂(volume.restrict (Set.Ioo (0 : ℝ) 1))) = _
  rw [restrict_Ioo_eq_restrict_Ioc]

/-- The Gaussian blur can be moved between the two arguments of the real
`L²(0, 1)` inner product. -/
theorem inner_gaussianBlurL2_swap (C γ : ℝ) (f g : Lp ℝ 2 unitIntervalMeasure) :
    inner ℝ (gaussianBlurL2 C γ f) g = inner ℝ f (gaussianBlurL2 C γ g) := by
  have hf : ⇑(gaussianBlurL2 C γ f) =ᵐ[unitIntervalMeasure] gaussianBlurFunction C γ f := by
    rw [gaussianBlurL2_apply]
    exact (gaussianBlurFunction_memLp C γ f).coeFn_toLp
  have hg : ⇑(gaussianBlurL2 C γ g) =ᵐ[unitIntervalMeasure] gaussianBlurFunction C γ g := by
    rw [gaussianBlurL2_apply]
    exact (gaussianBlurFunction_memLp C γ g).coeFn_toLp
  let F (x t : ℝ) := (gaussianKernel C γ (x - t) * f t) * g x
  have hF : Integrable (Function.uncurry F) (unitIntervalMeasure.prod unitIntervalMeasure) := by
    have hmajor : Integrable (fun z : ℝ × ℝ ↦ |C| * (‖g z.1‖ * ‖f z.2‖))
        (unitIntervalMeasure.prod unitIntervalMeasure) :=
      (((integrable_unitInterval g).norm.mul_prod (integrable_unitInterval f).norm).const_mul |C|)
    refine hmajor.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((continuous_gaussianDifference C γ).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f).comp_snd).mul (Lp.aestronglyMeasurable g).comp_fst
    · dsimp [F, Function.uncurry]
      rw [abs_mul, abs_mul]
      calc
        ‖gaussianKernel C γ (z.1 - z.2)‖ * ‖f z.2‖ * ‖g z.1‖ ≤
            |C| * ‖f z.2‖ * ‖g z.1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_gaussianKernel_le C γ _) (norm_nonneg _))
            (norm_nonneg _)
        _ = |C| * (‖g z.1‖ * ‖f z.2‖) := by ring
  calc
    inner ℝ (gaussianBlurL2 C γ f) g = ∫ x, ∫ t, F x t ∂unitIntervalMeasure ∂unitIntervalMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [Real.inner_apply, hx, gaussianBlurFunction_apply, ← integral_mul_const]
    _ = ∫ t, ∫ x, F x t ∂unitIntervalMeasure ∂unitIntervalMeasure :=
      integral_integral_swap hF
    _ = inner ℝ f (gaussianBlurL2 C γ g) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg] with t ht
      rw [Real.inner_apply, ht, gaussianBlurFunction_apply, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [F]
      rw [← neg_sub x t, gaussianKernel_neg]
      ring

/-- The Gaussian `L²(0, 1)` blur operator is self-adjoint for every amplitude and width. -/
theorem gaussianBlurL2_adjoint_eq (C γ : ℝ) :
    ContinuousLinearMap.adjoint (gaussianBlurL2 C γ) = gaussianBlurL2 C γ :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (inner_gaussianBlurL2_swap C γ)).symm

end Fredholm1D
