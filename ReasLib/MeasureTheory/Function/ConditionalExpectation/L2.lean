/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Function.L2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Conditional expectation as a least-squares approximation

On a finite measure space, orthogonal projection in real `L²` gives a
Pythagorean decomposition of squared error against a competitor measurable
for the conditioning σ-algebra. The two terms are the squared error of the
conditional expectation and its squared distance from the competitor. This
proves minimality, with equality exactly when the competitor agrees almost
everywhere with the conditional expectation.
-/

public section

namespace MeasureTheory

open scoped ProbabilityTheory InnerProductSpace

universe u

variable {Ω : Type u} {m0 m : MeasurableSpace Ω} {μ : Measure[m0] Ω}

/-- For real `L²` functions `X` and `Y` over a finite measure `μ`, with `Y` measurable for the
sub-σ-algebra `m`, the squared error against `Y` splits into the conditional-expectation error
and the squared `L²` distance from `Y` to `μ[X | m]`. -/
theorem condExp_sq_error_decomposition [IsFiniteMeasure μ] (hm : m ≤ m0) {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hY_meas : Measurable[m] Y) :
    ∫ ω, (X ω - Y ω) ^ 2 ∂μ =
      ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ + ∫ ω, (μ[X | m] ω - Y ω) ^ 2 ∂μ := by
  -- Local instance justification (defeq pin): lpMeas must use m0, the measurable space indexing μ.
  letI : MeasurableSpace Ω := m0
  -- Local instance justification (proof-local temporary data): Mathlib needs hm as a Fact to infer completeness and orthogonal projection for lpMeas.
  letI : Fact (m ≤ m0) := ⟨hm⟩
  let U : Submodule ℝ (Lp ℝ 2 μ) := lpMeas ℝ ℝ m 2 μ
  let X₂ : Lp ℝ 2 μ := hX.toLp X
  let Y₂ : Lp ℝ 2 μ := hY.toLp Y
  let Z₂ : Lp ℝ 2 μ := condExpL2 ℝ ℝ hm X₂
  have hY_mem : Y₂ ∈ U := by
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr ?_
    exact hY_meas.aestronglyMeasurable.congr <| by simpa [Y₂] using hY.coeFn_toLp.symm
  have hZ_ae : Z₂ =ᵐ[μ] μ[X | m] := by
    simpa [X₂, Z₂] using hX.condExpL2_ae_eq_condExp hm
  have hproj_sub : U.starProjection (X₂ - Y₂) = Z₂ - Y₂ := by
    rw [map_sub]
    rw [show U.starProjection X₂ = Z₂ by rfl]
    congr 1
    exact U.starProjection_eq_self_iff.mpr hY_mem
  have horth_sub : Uᗮ.starProjection (X₂ - Y₂) = X₂ - Z₂ := by
    rw [U.starProjection_orthogonal']
    change (X₂ - Y₂) - U.starProjection (X₂ - Y₂) = X₂ - Z₂
    rw [hproj_sub]
    abel
  have hpyth :
      ‖X₂ - Y₂‖ ^ 2 = ‖Z₂ - Y₂‖ ^ 2 + ‖X₂ - Z₂‖ ^ 2 := by
    simpa [hproj_sub, horth_sub, add_comm] using
      U.norm_sq_eq_add_norm_sq_starProjection (X₂ - Y₂)
  calc
    ∫ ω, (X ω - Y ω) ^ 2 ∂μ = ‖X₂ - Y₂‖ ^ 2 := by
      simpa [X₂, Y₂] using (L2.norm_sub_sq_eq_integral_sq hX.coeFn_toLp hY.coeFn_toLp).symm
    _ = ‖X₂ - Z₂‖ ^ 2 + ‖Z₂ - Y₂‖ ^ 2 := by
      rw [hpyth, add_comm]
    _ = ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ + ‖Z₂ - Y₂‖ ^ 2 := by
      congr 1
      simpa [X₂] using L2.norm_sub_sq_eq_integral_sq hX.coeFn_toLp hZ_ae
    _ = ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ + ∫ ω, (μ[X | m] ω - Y ω) ^ 2 ∂μ := by
      congr 1
      simpa [Y₂] using L2.norm_sub_sq_eq_integral_sq hZ_ae hY.coeFn_toLp

/-- Over a finite measure, the conditional expectation of a real `L²` function onto a
sub-σ-algebra has squared error at most that of any measurable `L²` predictor for that
sub-σ-algebra. -/
theorem condExp_sq_error_le [IsFiniteMeasure μ] (hm : m ≤ m0) {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hY_meas : Measurable[m] Y) :
    ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ ≤ ∫ ω, (X ω - Y ω) ^ 2 ∂μ := by
  rw [condExp_sq_error_decomposition hm hX hY hY_meas]
  have hnonneg : 0 ≤ ∫ ω, (μ[X | m] ω - Y ω) ^ 2 ∂μ := by
    exact integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- Over a finite measure, a real `L²` predictor `Y` measurable for a sub-σ-algebra `m`
attains the squared error of `μ[X | m]` for a real `L²` function `X` exactly when `Y` equals
that conditional expectation almost everywhere. -/
theorem condExp_sq_error_eq_iff [IsFiniteMeasure μ] (hm : m ≤ m0) {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hY_meas : Measurable[m] Y) :
    (∫ ω, (X ω - Y ω) ^ 2 ∂μ = ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ) ↔
      Y =ᵐ[μ] μ[X | m] := by
  have hcond : MemLp (μ[X | m]) 2 μ := MeasureTheory.MemLp.condExp (by norm_num) hX
  have hdiff : MemLp (μ[X | m] - Y) 2 μ := hcond.sub hY
  have hdecomp := condExp_sq_error_decomposition hm hX hY hY_meas
  have hsq_zero :
      (∫ ω, (μ[X | m] ω - Y ω) ^ 2 ∂μ = 0) ↔
        (fun ω ↦ (μ[X | m] ω - Y ω) ^ 2) =ᵐ[μ] 0 := by
    refine integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg ((μ[X | m] - Y) ω)) ?_
    simpa using hdiff.integrable_sq
  constructor
  · intro h
    have hs : ∫ ω, (μ[X | m] ω - Y ω) ^ 2 ∂μ = 0 := by
      linarith [hdecomp, h]
    have hsq : (fun ω ↦ (μ[X | m] ω - Y ω) ^ 2) =ᵐ[μ] 0 := hsq_zero.mp hs
    filter_upwards [hsq] with ω hω
    have hzero : μ[X | m] ω - Y ω = 0 := by
      simpa [sq] using hω
    linarith
  · intro h
    have hsq : (fun ω ↦ (μ[X | m] ω - Y ω) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [h] with ω hω
      simp [hω]
    have hs : ∫ ω, (μ[X | m] ω - Y ω) ^ 2 ∂μ = 0 := hsq_zero.mpr hsq
    linarith [hdecomp, hs]

/-- Over a finite measure, the conditional expectation onto a sub-σ-algebra minimizes squared
error among real `L²` predictors measurable for that sub-σ-algebra, with equality exactly for
predictors equal to the conditional expectation almost everywhere. -/
theorem condExp_sq_error_le_and_eq_iff [IsFiniteMeasure μ] (hm : m ≤ m0) {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hY_meas : Measurable[m] Y) :
    (∫ ω, (X ω - Y ω) ^ 2 ∂μ) ≥ ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ ∧
      ((∫ ω, (X ω - Y ω) ^ 2 ∂μ) = ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ ↔
        Y =ᵐ[μ] μ[X | m]) := by
  refine ⟨condExp_sq_error_le hm hX hY hY_meas, condExp_sq_error_eq_iff hm hX hY hY_meas⟩

end MeasureTheory
