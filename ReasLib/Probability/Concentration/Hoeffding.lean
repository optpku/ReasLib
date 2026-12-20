/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Hoeffding bounds for exponential moments

A mean-zero real random variable bounded in absolute value by one has
moment generating function at most `cosh t`, which in turn is at most
`exp (t² / 2)`. The conditional version bounds the conditional exponential
moment by `cosh (t C)` for a variable in `[-C, C]` with zero conditional
mean. The bounds come from the secant inequality for the exponential.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `|X| ≤ 1` almost surely and `X` has mean zero, then
`E[e^{t X}] ≤ cosh t ≤ e^{t^2 / 2}` for every real `t`. -/
theorem mgf_le_cosh_and_cosh_le_exp_half_sq_of_abs_le_one {X : Ω → ℝ}
    (hX_meas : AEMeasurable X μ) (hX_bdd : ∀ᵐ ω ∂μ, |X ω| ≤ 1) (hX_mean : μ[X] = 0) :
    ∀ t : ℝ,
      mgf X μ t ≤ Real.cosh t ∧
        Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  intro t
  have hX_mem : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [hX_bdd] with ω hω
    exact abs_le.mp hω
  have hX_int : Integrable X μ :=
    Integrable.of_bound hX_meas.aestronglyMeasurable 1 <|
      by simpa [Real.norm_eq_abs] using hX_bdd
  have hmgf_int : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX_meas hX_mem
  have hupper_int : Integrable (fun ω ↦ Real.cosh t + X ω * Real.sinh t) μ :=
    (integrable_const (Real.cosh t)).add (hX_int.mul_const (Real.sinh t))
  have hpoint :
      (fun ω ↦ Real.exp (t * X ω)) ≤ᵐ[μ]
        fun ω ↦ Real.cosh t + X ω * Real.sinh t := by
    filter_upwards [hX_bdd] with ω hω
    simpa only [mul_comm t (X ω)] using Real.exp_mul_le_cosh_add_mul_sinh hω t
  constructor
  · -- Integrate the pointwise secant-line bound and use the zero-mean hypothesis to remove the
    -- `sinh` term.
    calc
      mgf X μ t = ∫ ω, Real.exp (t * X ω) ∂μ := rfl
      _ ≤ ∫ ω, (Real.cosh t + X ω * Real.sinh t) ∂μ :=
        integral_mono_ae hmgf_int hupper_int hpoint
      _ = Real.cosh t + μ[X] * Real.sinh t := by
        rw [integral_add (integrable_const _) (hX_int.mul_const _), integral_const, smul_eq_mul,
          integral_mul_const]
        simp
      _ = Real.cosh t := by simp [hX_mean]
  · -- The Gaussian envelope for `cosh` is the textbook endpoint of Hoeffding's lemma.
    exact Real.cosh_le_exp_half_sq t

/-- An integrable variable almost surely in `[-C, C]` with zero conditional mean given `m` has
conditional exponential moment at most `cosh (t * C)` almost surely. -/
lemma condExp_exp_mul_le_cosh_of_mem_Icc_of_condExp_eq_zero
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {Z : Ω → ℝ} (C : NNReal) (t : ℝ)
    (hZ_int : Integrable Z μ) (hZ_mean : μ[Z | m] =ᵐ[μ] 0)
    (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (-(C : ℝ)) (C : ℝ)) :
    μ[fun ω ↦ Real.exp (t * Z ω) | m] ≤ᵐ[μ] fun _ ↦ Real.cosh (t * (C : ℝ)) := by
  by_cases hC : C = 0
  · -- In the degenerate branch the increment is almost surely zero, so the conditional expectation
    -- reduces to the constant `1 = cosh 0`.
    have hZ_zero : Z =ᵐ[μ] 0 := by
      filter_upwards [hZ_mem] with ω hω
      rcases hω with ⟨hlo, hhi⟩
      have hω0 : Z ω = 0 := by
        have hlo' : 0 ≤ Z ω := by simpa [hC] using hlo
        have hhi' : Z ω ≤ 0 := by simpa [hC] using hhi
        exact le_antisymm hhi' hlo'
      simp [hω0]
    have hExp_zero :
        (fun ω ↦ Real.exp (t * Z ω)) =ᵐ[μ] fun _ : Ω ↦ 1 := by
      filter_upwards [hZ_zero] with ω hω
      simp [hω]
    have hcond_congr :
        μ[fun ω ↦ Real.exp (t * Z ω) | m] =ᵐ[μ] μ[fun _ : Ω ↦ (1 : ℝ) | m] :=
      condExp_congr_ae (m := m) hExp_zero
    have hcond_one : μ[fun _ : Ω ↦ (1 : ℝ) | m] = fun _ : Ω ↦ 1 := condExp_const hm 1
    filter_upwards [hcond_congr] with ω hω
    rw [hcond_one] at hω
    simpa [hC] using hω.le
  · -- Scale to the symmetric interval [-1, 1], then use linearity of conditional expectation to remove
    -- the centered term after the secant-line bound.
    let V : Ω → ℝ := fun ω ↦ Z ω / (C : ℝ)
    let U : Ω → ℝ :=
      (fun _ ↦ Real.cosh (t * (C : ℝ))) + Real.sinh (t * (C : ℝ)) • V
    have hCpos : 0 < C := bot_lt_iff_ne_bot.mpr hC
    have hCpos_real : 0 < (C : ℝ) := by
      exact_mod_cast hCpos
    have hCne_real : (C : ℝ) ≠ 0 := ne_of_gt hCpos_real
    have hExp_int : Integrable (fun ω ↦ Real.exp (t * Z ω)) μ :=
      integrable_exp_mul_of_mem_Icc hZ_int.aestronglyMeasurable.aemeasurable hZ_mem
    have hV_int : Integrable V μ := by
      simpa [V, div_eq_mul_inv] using hZ_int.mul_const (1 / (C : ℝ))
    have hU_int : Integrable U μ := by
      exact (integrable_const (Real.cosh (t * (C : ℝ)))).add
        ((hV_int).smul (Real.sinh (t * (C : ℝ))))
    have hpoint : (fun ω ↦ Real.exp (t * Z ω)) ≤ᵐ[μ] U := by
      filter_upwards [hZ_mem] with ω hω
      have hVabs : |V ω| ≤ 1 := by
        have habs : |Z ω| ≤ (C : ℝ) := by
          exact abs_le.mpr hω
        have hdiv : |Z ω| / (C : ℝ) ≤ (C : ℝ) / (C : ℝ) :=
          div_le_div_of_nonneg_right habs C.2
        have hdiv' : |Z ω| / (C : ℝ) ≤ 1 := by
          simpa [hCne_real] using hdiv
        simpa [V, abs_div, abs_of_nonneg C.2] using hdiv'
      have hsec := Real.exp_mul_le_cosh_add_mul_sinh hVabs (t * (C : ℝ))
      rw [mul_comm (V ω) (t * (C : ℝ))] at hsec
      have hmul : (t * (C : ℝ)) * V ω = t * Z ω := by
        dsimp [V]
        field_simp [hCne_real]
      rw [hmul] at hsec
      simpa only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm (Real.sinh (t * (C : ℝ))) (V ω)] using hsec
    have hV_zero : μ[V | m] =ᵐ[μ] 0 := by
      have hV_smul : V = (1 / (C : ℝ)) • Z := by
        funext ω
        simp [V, div_eq_mul_inv, smul_eq_mul, mul_comm]
      calc
        μ[V | m] =ᵐ[μ] μ[(1 / (C : ℝ)) • Z | m] := by rw [hV_smul]
        _ =ᵐ[μ] (1 / (C : ℝ)) • μ[Z | m] := condExp_smul (1 / (C : ℝ)) Z m
        _ =ᵐ[μ] 0 := by
          filter_upwards [hZ_mean] with ω hω
          simp [hω]
    have hU_eq : μ[U | m] =ᵐ[μ] fun _ : Ω ↦ Real.cosh (t * (C : ℝ)) := by
      have hadd := condExp_add (integrable_const (Real.cosh (t * (C : ℝ))))
        ((hV_int).smul (Real.sinh (t * (C : ℝ)))) m
      have hsmul :
          μ[(Real.sinh (t * (C : ℝ))) • V | m] =ᵐ[μ]
            (Real.sinh (t * (C : ℝ))) • μ[V | m] :=
        condExp_smul (μ := μ) (m₀ := m0) (Real.sinh (t * (C : ℝ))) V m
      have hconst : μ[fun _ : Ω ↦ Real.cosh (t * (C : ℝ)) | m] =
          fun _ : Ω ↦ Real.cosh (t * (C : ℝ)) := condExp_const hm _
      filter_upwards [hadd, hsmul, hV_zero] with ω haddω hsmulω hzeroω
      change μ[(fun _ ↦ Real.cosh (t * (C : ℝ))) + Real.sinh (t * (C : ℝ)) • V | m] ω = _
      rw [haddω, Pi.add_apply, hconst, hsmulω]
      simp [hzeroω]
    have hmono :
        μ[fun ω ↦ Real.exp (t * Z ω) | m] ≤ᵐ[μ] μ[U | m] :=
      condExp_mono (m := m) hExp_int hU_int hpoint
    filter_upwards [hmono, hU_eq] with ω hω hωeq
    rw [hωeq] at hω
    exact hω

end ProbabilityTheory
