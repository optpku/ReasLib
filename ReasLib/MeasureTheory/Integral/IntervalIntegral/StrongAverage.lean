/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.Bochner.StrongOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Averages of strongly continuous families of operators -/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The norm bound for an average needs no completeness or measurability.
It also covers negative and zero increments. -/
theorem intervalIntegral.norm_inv_smul_integral_le {f : ℝ → Z} {C : ℝ} (h : ℝ)
    (hC : 0 ≤ C) (hf : ∀ r ∈ Ι 0 h, ‖f r‖ ≤ C) :
    ‖h⁻¹ • ∫ r in (0 : ℝ)..h, f r‖ ≤ C := by
  by_cases hh : h = 0
  · simpa [hh] using hC
  have hhabs := abs_ne_zero.mpr hh
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    _ ≤ |h|⁻¹ * (C * |h|) := by
      gcongr
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hf
    _ = C := by field_simp

namespace ContinuousLinearMap

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Z] [SMulCommClass 𝕜 ℝ Z]
  (F : ℝ → X →L[𝕜] Z)

/-- The strong average of a family on the interval from zero to `h`. -/
def strongIntervalAverage (h : ℝ) : X →L[𝕜] Z :=
  h⁻¹ • (ContinuousLinearMap.strongIntegral (volume.restrict (Ioc 0 h)) F -
    ContinuousLinearMap.strongIntegral (volume.restrict (Ioc h 0)) F)

variable [CompleteSpace X] [CompleteSpace Z]

theorem strongIntervalAverage_apply (h : ℝ)
    (hf : ∀ x, IntervalIntegrable (F · x) volume 0 h) (x : X) :
    strongIntervalAverage F h x = h⁻¹ • ∫ r in (0 : ℝ)..h, F r x := by
  have : SMulCommClass ℝ 𝕜 Z := SMulCommClass.symm _ _ _
  rw [strongIntervalAverage, smul_apply, sub_apply,
    ContinuousLinearMap.strongIntegral_apply _ _ (fun y => (hf y).1), ContinuousLinearMap.strongIntegral_apply _ _ (fun y => (hf y).2)]
  rfl

theorem norm_strongIntervalAverage_le (h : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, IntervalIntegrable (F · x) volume 0 h) (hb : ∀ r ∈ Ι 0 h, ‖F r‖ ≤ C) :
    ‖strongIntervalAverage F h‖ ≤ C := by
  refine opNorm_le_bound _ hC fun x => ?_
  rw [strongIntervalAverage_apply F _ hf]
  exact intervalIntegral.norm_inv_smul_integral_le h (mul_nonneg hC (norm_nonneg _))
    (fun r hr => (F r).le_of_opNorm_le (hb r hr) x)

/-- Strong continuity of the family gives strong convergence of its averages. -/
theorem tendsto_strongIntervalAverage_apply (hf : ∀ x, Continuous (F · x)) (x : X) :
    Tendsto (fun h => strongIntervalAverage F h x) (𝓝[≠] 0) (𝓝 (F 0 x)) := by
  simp_rw [strongIntervalAverage_apply F _ (fun y => (hf y).intervalIntegrable _ _)]
  have hd := intervalIntegral.integral_hasDerivAt_right ((hf x).intervalIntegrable 0 0)
    (hf x).aestronglyMeasurable.stronglyMeasurableAtFilter (hf x).continuousAt
  simpa only [zero_add, intervalIntegral.integral_same, sub_zero] using hd.tendsto_slope_zero

end ContinuousLinearMap
