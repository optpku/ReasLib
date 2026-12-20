/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet.Converse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Quadratic germs under arctangent

If a real path is three times continuously differentiable at zero and its
quadratic germ has zero constant term, composing it with arctangent
preserves the linear and quadratic coefficients. The result applies to
local angle coordinates that vanish at the base point.
-/

public section

namespace DFP.TwoLeg.Mixed

/-- Composing a path that is `C³` at zero and has a zero constant coefficient
with `Real.arctan` preserves its constant, linear, and quadratic germ coefficients.
The quadratic coefficient `a₂` corresponds to the second derivative `2 * a₂`. -/
theorem HasQuadraticGerm.arctan_of_zero
    {f : ℝ → ℝ} {a₁ a₂ : ℝ}
    (hf : HasQuadraticGerm f 0 a₁ a₂)
    (hregular : ContDiffAt ℝ 3 f 0) :
    HasQuadraticGerm (fun r ↦ Real.arctan (f r)) 0 a₁ a₂ := by
  have hf_coeff := hf.iteratedDeriv_coefficients_of_contDiffAt hregular
  have hf_zero : f 0 = 0 := by
    simpa only [iteratedDeriv_zero] using hf_coeff.1
  have hf_first : deriv f 0 = a₁ := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hf_coeff.2.1
  have hf_second : iteratedDeriv 2 f 0 = 2 * a₂ := hf_coeff.2.2
  have hone_le_three : (1 : WithTop ENat) ≤ (3 : WithTop ENat) := by
    norm_num
  have htwo_le_three : (2 : WithTop ENat) ≤ (3 : WithTop ENat) := by
    norm_num
  have hregular_one : ContDiffAt ℝ 1 f 0 := hregular.of_le hone_le_three
  have hfd : HasDerivAt f (deriv f 0) 0 :=
    (hregular_one.differentiableAt one_ne_zero).hasDerivAt
  have hatan : HasDerivAt (Real.arctan ∘ f)
      ((1 / (1 + f 0 ^ 2)) * deriv f 0) 0 := by
    exact hfd.arctan
  have hcomp_zero : (Real.arctan ∘ f) 0 = 0 := by
    simp only [Function.comp_apply, hf_zero, Real.arctan_zero]
  have hcomp_first : deriv (Real.arctan ∘ f) 0 = a₁ := by
    rw [hatan.deriv, hf_zero, hf_first]
    norm_num
  have hcomp_regular : ContDiffAt ℝ 3 (Real.arctan ∘ f) 0 := by
    exact hregular.arctan
  have harctan_regular : ContDiffAt ℝ 2 Real.arctan (f 0) := by
    exact Real.contDiff_arctan.contDiffAt.of_le htwo_le_three
  have hf_regular_two : ContDiffAt ℝ 2 f 0 := hregular.of_le htwo_le_three
  have hcomp_second_raw := iteratedDeriv_comp_two
    harctan_regular hf_regular_two
  have harctan_second : iteratedDeriv 2 Real.arctan 0 = 0 := by
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add (1 : ℝ))
    have hne : (1 : ℝ) + 0 ^ 2 ≠ 0 := by
      norm_num
    have hinv := (hasDerivAt_inv hne).comp 0 hden
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      show (1 : ℕ) = 0 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero,
      Real.deriv_arctan]
    simpa only [Function.comp_def, one_div, mul_zero] using hinv.deriv
  have hcomp_second : iteratedDeriv 2 (Real.arctan ∘ f) 0 = 2 * a₂ := by
    rw [hcomp_second_raw]
    simp only [hf_zero, harctan_second, Real.deriv_arctan, hf_first, hf_second]
    norm_num
  exact HasQuadraticGerm.of_contDiffAt_iteratedDeriv_two
    hcomp_regular hcomp_zero hcomp_first hcomp_second

end DFP.TwoLeg.Mixed
