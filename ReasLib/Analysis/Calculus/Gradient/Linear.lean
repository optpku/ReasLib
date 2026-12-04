/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Second
public import ReasLib.Analysis.Calculus.Gateaux
public import ReasLib.Analysis.Calculus.Gradient.Quadratic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quadratic functions from linear gradient fields

Suppose the Gâteaux derivative of a real-valued function on a real Hilbert space
is represented at each point `x` by `L x` under the Riesz map, for a continuous
linear operator `L`. The resulting Fréchet gradient is `L x). Integration along
the segment from zero to `x` gives `f x = f 0 + (1 / 2) * ⟪L x, x⟫_ℝ`.
The operator `L` is self-adjoint, and the quadratic formula gives twice continuous
Fréchet differentiability.
-/

public section

universe u

open ContinuousLinearMap
open Filter intervalIntegral
open InnerProductSpace
open scoped InnerProductSpace Gradient Topology

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace HasGateauxDerivativeOn

/-- A Gâteaux derivative field represented by a bounded linear operator on a real Hilbert space
gives the Fréchet gradient at every point. -/
private lemma hasGradientAt_linear
    (f : H → ℝ) (L : H →L[ℝ] H)
    (hGateaux : HasGateauxDerivativeOn f (fun x ↦ toDual ℝ H (L x)) Set.univ) (x : H) :
    HasGradientAt f (L x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact HasGateauxDerivativeOn.hasFDerivAt univ_mem hGateaux
    ((toDual ℝ H).continuous.comp L.continuous).continuousWithinAt

/-- If the Fréchet gradient of `f` is `L`, its restriction to the line `t ↦ t • x` has
derivative `t * ⟪L x, x⟫_ℝ`. -/
private lemma line_restriction_hasDerivAt
    (f : H → ℝ) (L : H →L[ℝ] H) (hgrad : ∀ x, HasGradientAt f (L x) x) (x : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (s • x)) (t * ⟪L x, x⟫_ℝ) t := by
  -- Compose the gradient derivative of `f` at `t • x` with the scalar line map `s ↦ s • x`.
  have hline : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
    simpa using ((hasDerivAt_id t).smul_const x)
  have hcomp := (hgrad (t • x)).hasFDerivAt.comp_hasDerivAt (x := t) hline
  -- Simplify the resulting scalar derivative using linearity of `L` and the inner product.
  convert! hcomp using 1
  simp [map_smul]

/-- For a function with Fréchet gradient `L`, integrating the derivative along the segment
from `0` to `x` gives the quadratic increment `f x - f 0`. -/
private lemma quadratic_increment_formula
    (f : H → ℝ) (L : H →L[ℝ] H) (hgrad : ∀ x, HasGradientAt f (L x) x) (x : H) :
    f x - f 0 = (1 / 2 : ℝ) * ⟪L x, x⟫_ℝ := by
  have hderiv :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ f (s • x)) (t * ⟪L x, x⟫_ℝ) t := by
    intro t ht
    exact line_restriction_hasDerivAt f L hgrad x t
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ t * ⟪L x, x⟫_ℝ) MeasureTheory.volume 0 1 := by
    exact
      Continuous.intervalIntegrable (μ := MeasureTheory.volume)
        (show Continuous (fun t : ℝ ↦ t * ⟪L x, x⟫_ℝ) by fun_prop) 0 1
  -- Apply the scalar FTC to the line restriction `t ↦ f (t • x)`.
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hEval : ∫ t in (0 : ℝ)..1, t * ⟪L x, x⟫_ℝ = (1 / 2 : ℝ) * ⟪L x, x⟫_ℝ := by
    -- The remaining integral is the elementary integral of `t` times a constant.
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
  rw [show (1 : ℝ) • x = x by simp, show (0 : ℝ) • x = 0 by simp, hEval] at hFTC
  linarith

/-- The quadratic function `y ↦ c + (1 / 2) * ⟪L y, y⟫_ℝ` has gradient
`(1 / 2) • ((L + L.adjoint) x)` at `x`. -/
private lemma quadratic_model_hasGradientAt (L : H →L[ℝ] H) (c : ℝ) (x : H) :
    HasGradientAt (fun y : H ↦ c + (1 / 2 : ℝ) * ⟪L y, y⟫_ℝ)
      ((1 / 2 : ℝ) • ((L + L.adjoint) x)) x := by
  have hq :
      HasGradientAt (ContinuousLinearMap.quadraticAffine L 0) ((L + L.adjoint) x) x := by
    simpa only [sub_zero] using L.quadraticAffine_hasGradientAt 0 x
  have hscaled := hq.hasFDerivAt.const_smul (1 / 2 : ℝ)
  have hshifted := hscaled.const_add c
  convert hshifted.hasGradientAt using 1
  · ext y
    simp [ContinuousLinearMap.quadraticAffine_apply]
  · apply (toDual ℝ H).injective
    ext y
    simp

omit [CompleteSpace H] in
/-- The quadratic function `y ↦ c + (1 / 2) * ⟪L y, y⟫_ℝ` is `C²`. -/
private lemma quadratic_model_contDiff_two (L : H →L[ℝ] H) (c : ℝ) :
    ContDiff ℝ 2 (fun y : H ↦ c + (1 / 2 : ℝ) * ⟪L y, y⟫_ℝ) := by
  have hmodel :
      ContDiff ℝ 2 (fun y : H ↦ (1 / 2 : ℝ) * ContinuousLinearMap.quadraticAffine L 0 y) :=
    (ContinuousLinearMap.quadraticAffine_contDiff_two L 0).const_smul (1 / 2 : ℝ)
  simpa [ContinuousLinearMap.quadraticAffine_apply] using contDiff_const.add hmodel

/-- If the Gâteaux derivative of `f` at each point `x` is the Riesz image of `L x`,
then `f` is the quadratic function `x ↦ f 0 + (1 / 2) * ⟪L x, x⟫_ℝ`. -/
theorem eq_quadratic_of_linear_gradient (f : H → ℝ) (L : H →L[ℝ] H)
    (hGateaux : HasGateauxDerivativeOn f (fun x ↦ toDual ℝ H (L x)) Set.univ) :
    f = fun x ↦ f 0 + (1 / 2 : ℝ) * ⟪L x, x⟫_ℝ := by
  let hgrad : ∀ x, HasGradientAt f (L x) x := fun x ↦
    hasGradientAt_linear f L hGateaux x
  funext x
  -- The line-integral identity gives the increment of `f` from `0` to `x`.
  have hx := quadratic_increment_formula f L hgrad x
  linarith

/-- A continuous linear operator that represents the Gâteaux derivative of a real-valued
function at every point via the Riesz map is self-adjoint. -/
theorem isSelfAdjoint_of_linear_gradient (f : H → ℝ) (L : H →L[ℝ] H)
    (hGateaux : HasGateauxDerivativeOn f (fun x ↦ toDual ℝ H (L x)) Set.univ) :
    IsSelfAdjoint L := by
  let hgrad : ∀ x, HasGradientAt f (L x) x := fun x ↦
    hasGradientAt_linear f L hGateaux x
  have hquad := eq_quadratic_of_linear_gradient f L hGateaux
  rw [isSelfAdjoint_iff']
  ext x
  -- Compare the given gradient of `f` with the gradient of the quadratic model at the same point.
  have hfx : HasGradientAt f (L x) x := hgrad x
  have hqx :
      HasGradientAt (fun y : H ↦ f 0 + (1 / 2 : ℝ) * ⟪L y, y⟫_ℝ)
        ((1 / 2 : ℝ) • ((L + L.adjoint) x)) x :=
    quadratic_model_hasGradientAt L (f 0) x
  have hrew : HasGradientAt f ((1 / 2 : ℝ) • ((L + L.adjoint) x)) x := by
    rw [hquad]
    simpa using hqx
  have hx : L x = (1 / 2 : ℝ) • ((L + L.adjoint) x) := hfx.unique hrew
  -- Clear the factor `1 / 2` to isolate the pointwise equality `L x = L.adjoint x`.
  have hsum : L x + L x = L x + L.adjoint x := by
    calc
      L x + L x = (2 : ℝ) • L x := by simp [two_smul]
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • ((L + L.adjoint) x)) := by rw [hx]
      _ = (L + L.adjoint) x := by simp [smul_smul]
      _ = L x + L.adjoint x := by simp [add_apply]
  simpa [star_eq_adjoint] using (add_left_cancel hsum).symm

/-- A real-valued function whose Gâteaux derivative is represented everywhere by a bounded
linear gradient field is `C²`. -/
theorem contDiff_two_of_linear_gradient (f : H → ℝ) (L : H →L[ℝ] H)
    (hGateaux : HasGateauxDerivativeOn f (fun x ↦ toDual ℝ H (L x)) Set.univ) :
    ContDiff ℝ 2 f := by
  -- Rewrite `f` as the explicit quadratic model and then use the established `C²` regularity.
  rw [eq_quadratic_of_linear_gradient f L hGateaux]
  exact quadratic_model_contDiff_two L (f 0)

/-- A real-valued function whose Gâteaux derivative is represented everywhere by a bounded
linear gradient field is twice Fréchet differentiable within the whole space at each point. -/
theorem twiceFrechetDifferentiableWithinAt_of_linear_gradient
    (f : H → ℝ) (L : H →L[ℝ] H)
    (hGateaux : HasGateauxDerivativeOn f (fun x ↦ toDual ℝ H (L x)) Set.univ) (x : H) :
    TwiceFrechetDifferentiableWithinAt ℝ f Set.univ x := by
  exact (contDiff_two_of_linear_gradient f L hGateaux).twiceFrechetDifferentiableWithinAt_univ x

end HasGateauxDerivativeOn
