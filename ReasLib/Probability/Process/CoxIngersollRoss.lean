/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.Probability.LaplaceTransform.Atom
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cox–Ingersoll–Ross coefficients and the zero-drift transform

The drift and diffusion coefficients are `a (b - x⁺)` and `sqrt (γ x⁺)`.
For the zero-drift case the module defines the Laplace transform
`exp (-λ x / (1 + (γ / 2) * λ * t))`, with the Feller branching normalization
at `γ = 2`. If a nonnegative random variable has this transform, then for
positive `γ` and `t` its mass at zero is `exp (-2 * x / (γ * t))`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 26.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace ProbabilityTheory

/-- The diffusion coefficient `σ(t, x) = sqrt (γ x⁺)` of the one-dimensional
Cox--Ingersoll--Ross / Feller branching SDE. -/
def cirDiffusionCoeff (γ : NNReal) : NNReal → ℝ → ℝ :=
  fun _ x ↦ Real.sqrt ((γ : ℝ) * x⁺)

/-- Evaluating the CIR diffusion coefficient gives `sqrt (γ x⁺)`. -/
theorem cirDiffusionCoeff_apply (γ : NNReal) (t : NNReal) (x : ℝ) :
    cirDiffusionCoeff γ t x = Real.sqrt ((γ : ℝ) * x⁺) := by
  rfl

/-- The drift coefficient `β(t, x) = a (b - x⁺)` of the one-dimensional
Cox--Ingersoll--Ross / Feller branching SDE. -/
def cirDriftCoeff (a b : NNReal) : NNReal → ℝ → ℝ :=
  fun _ x ↦ (a : ℝ) * ((b : ℝ) - x⁺)

/-- Evaluating the CIR drift coefficient gives `a (b - x⁺)`. -/
theorem cirDriftCoeff_apply (a b : NNReal) (t : NNReal) (x : ℝ) :
    cirDriftCoeff a b t x = (a : ℝ) * ((b : ℝ) - x⁺) := by
  rfl

/-- In the case `a = b = 0`, the Laplace transform of the nonnegative square-root
diffusion started from `x ≥ 0` is
`φ(t, λ, x) = exp (- λ x / ((γ / 2) λ t + 1))`. -/
def cirLaplaceTransform (γ t x : NNReal) : ℝ → ℝ :=
  fun l ↦ Real.exp (-(((x : ℝ) * l) / ((((γ : ℝ) / 2) * l * (t : ℝ)) + 1)))

/-- Evaluating `cirLaplaceTransform γ t x` gives the exponential formula
`exp (- λ x / ((γ / 2) λ t + 1))`. -/
theorem cirLaplaceTransform_apply (γ t x : NNReal) (l : ℝ) :
    cirLaplaceTransform γ t x l =
      Real.exp (-(((x : ℝ) * l) / ((((γ : ℝ) / 2) * l * (t : ℝ)) + 1))) := by
  rfl

/-- At time `0`, the CIR Laplace transform is the initial value `exp (- λ x)`. -/
theorem cirLaplaceTransform_zero_time (γ x : NNReal) (l : ℝ) :
    cirLaplaceTransform γ 0 x l = Real.exp (-((x : ℝ) * l)) := by
  simp [cirLaplaceTransform]

/-- For `γ = 2`, the CIR Laplace transform becomes `exp (- λ x / (λ t + 1))`, the
Feller branching-diffusion Laplace-transform formula. -/
theorem cirLaplaceTransform_gamma_two (t x : NNReal) (l : ℝ) :
    cirLaplaceTransform 2 t x l =
      Real.exp (-(((x : ℝ) * l) / (l * (t : ℝ) + 1))) := by
  rw [cirLaplaceTransform_apply]
  norm_num

/-- At positive time `t` with positive branching coefficient `γ`, the CIR Laplace
transform starting at `z` converges to `exp (-2 z / (γ t))` along natural parameters. -/
theorem tendsto_cirLaplaceTransform_nat
    {γ z t : NNReal} (hγ : 0 < γ) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ cirLaplaceTransform γ t z (n : ℝ)) atTop
      (nhds (Real.exp (-(2 * (z : ℝ)) / ((γ : ℝ) * (t : ℝ))))) := by
  have hd : (((γ : ℝ) / 2) * (t : ℝ)) ≠ 0 := by
    positivity
  have hratio :
      Tendsto
        (fun n : ℕ ↦ ((0 : ℝ) + (z : ℝ) * n) / (1 + (((γ : ℝ) / 2) * (t : ℝ)) * n))
        atTop
        (nhds ((z : ℝ) / (((γ : ℝ) / 2) * (t : ℝ)))) := by
    -- Rewrite the rational factor into the standard affine-over-affine limit template.
    simpa using
      (tendsto_add_mul_div_add_mul_atTop_nhds
        (0 : ℝ) 1 (z : ℝ) hd)
  have hexp :
      Tendsto
        (fun n : ℕ ↦
          Real.exp (-(((0 : ℝ) + (z : ℝ) * n) / (1 + (((γ : ℝ) / 2) * (t : ℝ)) * n))))
        atTop
        (nhds (Real.exp (-((z : ℝ) / (((γ : ℝ) / 2) * (t : ℝ)))))) := by
    -- Continuity of `exp` transfers the scalar limit to the explicit Laplace formula.
    exact Real.continuous_exp.continuousAt.tendsto.comp hratio.neg
  have hexp_eq :
      Real.exp (-((z : ℝ) / (((γ : ℝ) / 2) * (t : ℝ)))) =
        Real.exp (-(2 * (z : ℝ)) / ((γ : ℝ) * (t : ℝ))) := by
    have hγ0 : (γ : ℝ) ≠ 0 := by positivity
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    congr 1
    field_simp [hγ0, ht0]
  -- Rewrite `cirLaplaceTransform` into the same scalar normal form and conclude.
  have hrewrite :
      (fun n : ℕ ↦ cirLaplaceTransform γ t z (n : ℝ)) =ᶠ[atTop]
        (fun n ↦
          Real.exp (-(((0 : ℝ) + (z : ℝ) * n) / (1 + (((γ : ℝ) / 2) * (t : ℝ)) * n)))) := by
    exact Filter.Eventually.of_forall fun n ↦ by
      dsimp
      rw [cirLaplaceTransform_apply]
      ring
  have hexp' :
      Tendsto
        (fun n : ℕ ↦
          Real.exp (-(((0 : ℝ) + (z : ℝ) * n) / (1 + (((γ : ℝ) / 2) * (t : ℝ)) * n))))
        atTop
        (nhds (Real.exp (-(2 * (z : ℝ)) / ((γ : ℝ) * (t : ℝ))))) := by
    simpa [hexp_eq] using hexp
  exact Tendsto.congr' hrewrite.symm hexp'

/-- A nonnegative random variable `Zt` under `Pz` with the Laplace transform of the
Feller branching diffusion `dZ_t = sqrt (γ Z_t) dW_t` started at `z` has mass
`exp (-2 z / (γ t))` at zero, for positive `γ` and `t`. -/
theorem fellerBranchingDiffusion_extinctionProbability_eq {Ω : Type*} [MeasurableSpace Ω]
    (Pz : ProbabilityMeasure Ω) (Zt : Ω → NNReal)
    {γ z t : NNReal} (hγ : 0 < γ) (ht : 0 < t)
    (hLaplace : ∀ l : NNReal,
      ∫ ω, Real.exp (-((l : ℝ) * (Zt ω : ℝ))) ∂(Pz : Measure Ω) =
        cirLaplaceTransform γ t z l) :
    (Pz : Measure Ω) {ω | Zt ω = 0} =
      ENNReal.ofReal (Real.exp (-(2 * (z : ℝ)) / ((γ : ℝ) * (t : ℝ)))) := by
  let μ : Measure Ω := (Pz : Measure Ω)
  let A : Set Ω := {ω | Zt ω = 0}
  let F : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (-((n : ℝ) * (Zt ω : ℝ)))
  have hF1_int : Integrable (F 1) μ := by
    by_contra hF1_notInt
    have h1 : ∫ ω, F 1 ω ∂μ = cirLaplaceTransform γ t z 1 := by
      simpa [F, μ] using hLaplace 1
    rw [MeasureTheory.integral_undef hF1_notInt] at h1
    rw [cirLaplaceTransform_apply] at h1
    exact (Real.exp_ne_zero _ ) h1.symm
  have hZt_meas :
      AEMeasurable (fun ω ↦ (Zt ω : ℝ)) μ := by
    have hExp_meas : AEMeasurable (F 1) μ := by
      exact hF1_int.aemeasurable
    have hExp_meas' :
        AEMeasurable (fun ω ↦ Real.exp ((-1 : ℝ) * (Zt ω : ℝ))) μ := by
      simpa [F] using hExp_meas
    -- Recover measurability of `Zt` from measurability of `exp (-Zt)`.
    exact
      Real.aemeasurable_of_aemeasurable_exp_mul
        (μ := μ) (f := fun ω ↦ (Zt ω : ℝ)) (t := (-1 : ℝ)) (by norm_num) hExp_meas'
  have hLimit := tendsto_integral_exp_neg_nat_mul_atTop μ Zt
    (aemeasurable_coe_nnreal_real_iff.mp hZt_meas)
  have hLaplaceNat :
      (fun n : ℕ ↦ ∫ ω, Real.exp (-((n : ℝ) * (Zt ω : ℝ))) ∂μ) =
        fun n : ℕ ↦ cirLaplaceTransform γ t z (n : ℝ) := by
    funext n
    simpa [μ] using hLaplace (n : NNReal)
  rw [hLaplaceNat] at hLimit
  have hMeasureReal := tendsto_nhds_unique hLimit (tendsto_cirLaplaceTransform_nat hγ ht)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) ENNReal.ofReal_ne_top).1
  simpa [A, Measure.real_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hMeasureReal

end ProbabilityTheory
