/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import ReasLib.Analysis.Normed.ClosedBall
public import ReasLib.MeasureTheory.Measure.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ReasLib.MeasureTheory.Measure.Haar.Average

/-!
# Differentiation over translated dilates

In a real normed space of finite dimension, the normalized mass of a
shrinking ball tends to zero at Haar-almost every point of a null set for
the given measure. A containing ball gives the same conclusion for translated
dilates of any bounded set. If the set has positive volume, the averages of
a locally integrable Banach-valued function over its translated dilates
converge almost everywhere, by comparison with the same containing balls.
-/

public section

open MeasureTheory Metric Set Filter
open scoped Pointwise Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A C : Set E} {R : ℝ}

private theorem tendsto_mul_right_nhdsGT_zero (hR : 0 < R) :
    Tendsto (fun r : ℝ => r * R) (𝓝[>] 0) (𝓝[>] 0) := by
  simp_rw [mul_comm _ R]
  exact tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hR).ge

/-- Ball density of a locally finite measure at almost every point of a null set. -/
theorem Measure.ae_tendsto_closedBall_div_pow_of_measure_zero
    (μ ν : Measure E) [IsLocallyFiniteMeasure μ] [ν.IsAddHaarMeasure]
    (hA : μ A = 0) (hR : 0 < R) :
    ∀ᵐ x ∂ν.restrict A, Tendsto
      (fun r : ℝ => μ.real (closedBall x (r * R)) / r ^ Module.finrank ℝ E)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_restrict_of_ae (s := A) (Besicovitch.ae_tendsto_rnDeriv μ ν),
    Measure.rnDeriv_ae_eq_zero_restrict_of_measure_zero (ν := ν) hA] with x hx hz
  rw [show μ.rnDeriv ν x = 0 from hz] at hx
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hx.comp (tendsto_mul_right_nhdsGT_zero hR))
  let c := R ^ Module.finrank ℝ E * ν.real (ball 0 1)
  have h : Tendsto (fun r => (μ (closedBall x (r * R)) /
      ν (closedBall x (r * R))).toReal * c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, zero_mul] using hr.mul_const c
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr'
  change 0 < r at hr'
  have hv : 0 < ν.real (ball (0 : E) 1) := ENNReal.toReal_pos
    (measure_ball_pos ν (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  rw [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
    ν.addHaar_real_closedBall x (mul_pos hr' hR).le, mul_pow]
  dsimp only [c]
  field_simp

/-- Normalized mass of translated dilates of any bounded set. -/
theorem Measure.ae_tendsto_translated_smul_div_pow_of_measure_zero
    (μ ν : Measure E) [IsLocallyFiniteMeasure μ] [ν.IsAddHaarMeasure]
    (hA : μ A = 0) (hC : Bornology.IsBounded C) :
    ∀ᵐ x ∂ν.restrict A, Tendsto
      (fun r : ℝ => μ.real ({x} + r • C) / r ^ Module.finrank ℝ E)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hR, hRC⟩ := hC.subset_closedBall_lt (0 : ℝ) (0 : E)
  filter_upwards [μ.ae_tendsto_closedBall_div_pow_of_measure_zero ν hA hR] with x hx
  refine squeeze_zero' ?_ ?_ hx
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg measureReal_nonneg (pow_nonneg (le_of_lt hr) _)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hs := singleton_add_smul_subset_closedBall_of_subset hRC (le_of_lt hr) x
    exact div_le_div_of_nonneg_right (measureReal_mono hs measure_closedBall_lt_top.ne)
      (pow_nonneg (le_of_lt hr) _)

private theorem translated_smul_comparison (ν : Measure E) [ν.IsAddHaarMeasure]
    (hRC : C ⊆ closedBall 0 R) (hR : 0 < R) (hv : 0 < ν.real C) (x : E) :
    ∀ᶠ (r : ℝ) in 𝓝[>] 0, {x} + r • C ⊆ closedBall x (r * R) ∧
      0 < ν.real ({x} + r • C) ∧ ν.real (closedBall x (r * R)) ≤
        R ^ Module.finrank ℝ E * ν.real (ball 0 1) / ν.real C * ν.real ({x} + r • C) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  refine ⟨singleton_add_smul_subset_closedBall_of_subset hRC hr.le x, ?_⟩
  rw [ν.addHaar_real_singleton_add_smul x hr.le, ν.addHaar_real_closedBall x (mul_pos hr hR).le,
    mul_pow]
  refine ⟨mul_pos (pow_pos hr _) hv, le_of_eq ?_⟩
  rw [mul_assoc, mul_left_comm _ (r ^ _), div_mul_cancel₀ _ hv.ne']

/-- Differentiation on translated dilates of an arbitrary bounded set of
positive Haar volume. The model set may be disconnected and need not contain zero. -/
theorem LocallyIntegrable.ae_tendsto_setAverage_translated_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ν : Measure E} [ν.IsAddHaarMeasure] {f : E → F} (hf : LocallyIntegrable f ν)
    (hC : Bornology.IsBounded C) (hpos : 0 < ν C) :
    ∀ᵐ x ∂ν, Tendsto (fun r : ℝ => ⨍ y in {x} + r • C, f y ∂ν)
      (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨R, hR, hRC⟩ := hC.subset_closedBall_lt (0 : ℝ) (0 : E)
  have hv : 0 < ν.real C := ENNReal.toReal_pos hpos.ne' hC.measure_lt_top.ne
  exact hf.ae_tendsto_setAverage_of_subset_closedBall
    (ι := ℝ) (S := fun x (r : ℝ) => ({x} : Set E) + r • C) (δ := fun r => r * R)
    (K := R ^ Module.finrank ℝ E * ν.real (ball 0 1) / ν.real C)
    (tendsto_mul_right_nhdsGT_zero hR) (translated_smul_comparison ν hRC hR hv)

end MeasureTheory

/-- For a locally finite measure on `ℝ^d` and a positive constant `R`, the mass of
`closedBall x (R * r)` divided by `r ^ d` tends to zero as `r` decreases to zero,
Lebesgue-almost everywhere on a `μ`-null set. -/
theorem MeasureTheory.Measure.ae_tendsto_closedBall_density_zero
    {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure μ]
    {A : Set (Fin d → ℝ)} (hA_null : μ A = 0) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂(volume.restrict A),
      Tendsto
        (fun r : ℝ ↦ μ.real (Metric.closedBall x (R * r)) / r ^ d)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Module.finrank_fin_fun, mul_comm R] using
    μ.ae_tendsto_closedBall_div_pow_of_measure_zero volume hA_null hR

/-- For a locally finite measure on `ℝ^d`, the normalized masses of the translated
dilates of a bounded open convex set `C` containing `0` converge to `0` at Lebesgue-almost every
point of a `μ`-null set. -/
@[deprecated_arg hC_convex _hC_convex (since := "2026-12-15"),
  deprecated_arg hC_open _hC_open (since := "2026-12-15"),
  deprecated_arg h0C _h0C (since := "2026-12-15")]
theorem MeasureTheory.Measure.ae_tendsto_translated_smul_density_zero
    {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure μ]
    {A C : Set (Fin d → ℝ)}
    (hA_null : μ A = 0) (hC_bounded : Bornology.IsBounded C)
    (_hC_convex : Convex ℝ C) (_hC_open : IsOpen C) (_h0C : (0 : Fin d → ℝ) ∈ C) :
    ∀ᵐ x ∂(volume.restrict A),
      Tendsto
        (fun r : ℝ ↦ μ.real (({x} : Set (Fin d → ℝ)) + r • C) / r ^ d)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Module.finrank_fin_fun] using
    μ.ae_tendsto_translated_smul_div_pow_of_measure_zero volume hA_null hC_bounded

namespace MeasureTheory

/-- For a locally integrable function on `ℝ^d`, the averages over the dilates
`x + r C` of an open bounded convex set `C` containing `0` converge almost everywhere to the value
`f x` as `r ↓ 0`. -/
@[deprecated_arg hC_convex _hC_convex (since := "2026-12-15")]
theorem LocallyIntegrable.ae_tendsto_average_translated_smul {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : LocallyIntegrable f volume)
    {C : Set (Fin d → ℝ)} (hC_open : IsOpen C) (_hC_convex : Convex ℝ C)
    (hC_bounded : Bornology.IsBounded C) (hC_zero : (0 : Fin d → ℝ) ∈ C) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun r : ℝ ↦ ⨍ y in ({x} + r • C), f y ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  exact hf.ae_tendsto_setAverage_translated_smul hC_bounded
    (hC_open.measure_pos volume ⟨0, hC_zero⟩)

end MeasureTheory
