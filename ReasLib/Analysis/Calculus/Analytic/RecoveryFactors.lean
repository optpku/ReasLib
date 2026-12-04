/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Analyticity and differentiation of recovery factors

The map `AnalyticRecovery.recoveryFactors` forms a radius quotient, a shape
quotient, and a third component copied from the spectral factor pair. If both
input pairs are analytic at a point and both denominators are nonzero there,
the resulting triple is analytic at that point. For a real input variable,
the derivatives of the four factor components give an explicit derivative
of the triple by the product and quotient rules.
-/

public section

noncomputable section

namespace AnalyticRecovery

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quotient package used by a two-factor radius/shape recovery map. -/
@[expose] def recoveryFactors (S G : E → ℝ × ℝ) (x : E) : ℝ × ℝ × ℝ :=
  ((S x).1 * (G x).1 / ((S x).2 * (G x).2),
    (S x).2 * (G x).2 ^ 2 / ((S x).1 * (G x).1 ^ 2),
    (S x).2)

/- ReasLib/Analysis/Calculus/Analytic/RecoveryFactors.lean:
Source module from DFP-ReasBook-4-32-1. -/
/-- Analytic spectral and gradient factor pairs `S` and `G` give an analytic
radius/shape recovery map at `x` when the quotient denominators
`(S x).2 * (G x).2` and `(S x).1 * (G x).1 ^ 2` are nonzero there. -/
theorem analyticAt_recoveryFactors
    {S G : E → ℝ × ℝ} {x : E}
    (hS : AnalyticAt ℝ S x) (hG : AnalyticAt ℝ G x)
    (hRadius : (S x).2 * (G x).2 ≠ 0)
    (hShape : (S x).1 * (G x).1 ^ 2 ≠ 0) :
    AnalyticAt ℝ (recoveryFactors S G) x := by
  have hS₁ : AnalyticAt ℝ (fun y ↦ (S y).1) x := analyticAt_fst.comp hS
  have hS₂ : AnalyticAt ℝ (fun y ↦ (S y).2) x := analyticAt_snd.comp hS
  have hG₁ : AnalyticAt ℝ (fun y ↦ (G y).1) x := analyticAt_fst.comp hG
  have hG₂ : AnalyticAt ℝ (fun y ↦ (G y).2) x := analyticAt_snd.comp hG
  have hRadiusDen : AnalyticAt ℝ
      (fun y ↦ (S y).2 * (G y).2) x := hS₂.mul hG₂
  have hShapeDen : AnalyticAt ℝ
      (fun y ↦ (S y).1 * (G y).1 ^ 2) x := hS₁.mul (hG₁.pow 2)
  have hRadiusNum : AnalyticAt ℝ
      (fun y ↦ (S y).1 * (G y).1) x := hS₁.mul hG₁
  have hShapeNum : AnalyticAt ℝ
      (fun y ↦ (S y).2 * (G y).2 ^ 2) x := hS₂.mul (hG₂.pow 2)
  have hRadius : AnalyticAt ℝ
      (fun y ↦ (S y).1 * (G y).1 / ((S y).2 * (G y).2)) x :=
    hRadiusNum.div hRadiusDen hRadius
  have hShape : AnalyticAt ℝ
      (fun y ↦ (S y).2 * (G y).2 ^ 2 / ((S y).1 * (G y).1 ^ 2)) x :=
    hShapeNum.div hShapeDen hShape
  have hTriple := hRadius.prod (hShape.prod hS₂)
  unfold recoveryFactors
  apply hTriple.congr
  filter_upwards [] with y
  rfl

/-- Component derivatives of real factor pairs `S` and `G` at `x` determine the
radius, shape, and high-scale derivatives of their recovery map, provided both
quotient denominators are nonzero at `x`. -/
theorem hasDerivAt_recoveryFactors
    (S G : ℝ → ℝ × ℝ) (s₁ s₂ g₁ g₂ x : ℝ)
    (hS₁ : HasDerivAt (fun t ↦ (S t).1) s₁ x)
    (hS₂ : HasDerivAt (fun t ↦ (S t).2) s₂ x)
    (hG₁ : HasDerivAt (fun t ↦ (G t).1) g₁ x)
    (hG₂ : HasDerivAt (fun t ↦ (G t).2) g₂ x)
    (hRadius : (S x).2 * (G x).2 ≠ 0)
    (hShape : (S x).1 * (G x).1 ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ recoveryFactors S G t)
      (((s₁ * (G x).1 + (S x).1 * g₁) * ((S x).2 * (G x).2) -
          ((S x).1 * (G x).1) * (s₂ * (G x).2 + (S x).2 * g₂)) /
          ((S x).2 * (G x).2) ^ 2,
        (((s₂ * (G x).2 ^ 2 + (S x).2 * (2 * (G x).2 * g₂)) *
              ((S x).1 * (G x).1 ^ 2) -
            ((S x).2 * (G x).2 ^ 2) *
              (s₁ * (G x).1 ^ 2 + (S x).1 * (2 * (G x).1 * g₁))) /
            ((S x).1 * (G x).1 ^ 2) ^ 2,
          s₂)) x := by
  have hnumRadius := hS₁.mul hG₁
  have hdenRadius := hS₂.mul hG₂
  have hnumShape := hS₂.mul (hG₂.pow 2)
  have hdenShape := hS₁.mul (hG₁.pow 2)
  have hRadiusDeriv := hnumRadius.div hdenRadius hRadius
  have hShapeDeriv := hnumShape.div hdenShape hShape
  simpa only [recoveryFactors, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    hRadiusDeriv.prodMk (hShapeDeriv.prodMk hS₂)

end AnalyticRecovery
