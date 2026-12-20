/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.CompositionPotential
public import ReasLib.Analysis.Convex.BetaCompatibility
public import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Third derivative of a composition potential

For a standard self-concordant outer potential and a β-compatible inner map, this
module bounds the third directional derivative of the composition with its second
coordinate fixed. The bound combines the outer cubic term, a mixed Hessian term
controlled by the Hessian local norm, and a gradient pairing controlled by membership
of the negative partial gradient in the inner dual cone.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

namespace ConvexAnalysis

open scoped Gradient HessianLocalNorm

noncomputable section

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]

omit [CompleteSpace E₁] in
private theorem compositionPotential_cross_le_sigma
    {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x h : E₁} {z : E₃}
    (hH : @ContinuousLinearMap.IsPositive ℝ (E₂ × E₃) _
      (L2Prod.normedAddCommGroupToProd E₂ E₃) (L2Prod.innerProductSpaceToProd E₂ E₃)
      (@hessian (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
        (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z)))
    (hlocal : @hessianLocalNorm (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z)
      (-(ReasLib.secondDirectionalFDeriv ξ x h, 0)) ≤ compositionPotentialSigmaTwo Φ ξ x z h) :
    let l : E₂ × E₃ := (fderiv ℝ ξ x h, 0)
    @inner ℝ (E₂ × E₃) (L2Prod.innerProductSpaceToProd E₂ E₃).toInner
      (@hessian (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
        (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z) l)
      (ReasLib.secondDirectionalFDeriv ξ x h, 0) ≤
      Real.sqrt (compositionPotentialSigmaOne Φ ξ x z h) *
        compositionPotentialSigmaTwo Φ ξ x z h := by
  intro l
  have hcross := @abs_inner_hessian_le_localNorm_mul (E₂ × E₃)
    (L2Prod.normedAddCommGroupToProd E₂ E₃) (L2Prod.innerProductSpaceToProd E₂ E₃)
    (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z) l (ReasLib.secondDirectionalFDeriv ξ x h, 0) hH
  rw [@hessianLocalNorm_neg (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
    (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃)] at hlocal
  exact (le_abs_self _).trans
    (hcross.trans (mul_le_mul_of_nonneg_left hlocal (Real.sqrt_nonneg _)))

omit [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃] in
private theorem compositionPotential_thirdD_pairing_le
    {Q₁ : Set E₁} {K : ConvexCone ℝ E₂} {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ}
    {β : NNReal} {ξ : E₁ → E₂} {x h : E₁} {z : E₃}
    (hξ : IsBetaCompatibleWith Q₁ K F β ξ) (hx : x ∈ interior Q₁)
    (hdual : -∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x) ∈ ProperCone.innerDual (K : Set E₂)) :
    inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (ReasLib.thirdDirectionalFDeriv ξ x h) ≤
      3 * (β : ℝ) * compositionPotentialSigmaTwo Φ ξ x z h * Real.sqrt (sigmaThree F x h) := by
  let g : E₂ := ∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)
  let s : E₂ :=
    (3 * (β : ℝ) * ‖h‖[F; x]) • (-ReasLib.secondDirectionalFDeriv ξ x h) +
      ReasLib.thirdDirectionalFDeriv ξ x h
  have hs : s ∈ K := hξ.compatibility_bound_sign_reversal hx h
  have hpair : inner ℝ g s ≤ 0 := by
    have h := ProperCone.mem_innerDual.mp hdual hs
    change 0 ≤ inner ℝ s (-g) at h
    rw [inner_neg_right, neg_nonneg] at h
    exact (real_inner_comm _ _).le.trans h
  dsimp [g, s] at hpair
  rw [inner_add_right, inner_smul_right, inner_neg_right] at hpair
  rw [compositionPotentialSigmaTwo_def, sqrt_sigmaThree]
  linarith

/-- For an outer potential that is standard self-concordant in the coordinatewise L² geometry
and a β-compatible inner map, the third directional derivative of the fixed-coordinate
potential is bounded by the sum of the ambient cubic, mixed Hessian and cone pairing bounds.
The mixed estimate assumes local-norm control of the negative lifted second derivative by σ₂,
and the cone estimate assumes that the negative first-coordinate gradient lies in the inner dual. -/
theorem compositionPotential_d3_le_sigmaBound
    {dom : Set (E₂ × E₃)} {Q₁ : Set E₁} {K : ConvexCone ℝ E₂}
    {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {β : NNReal} {x h : E₁} {z : E₃}
    (hΦ : @IsStandardSelfConcordantOn (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) dom Φ)
    (hyz : (ξ x, z) ∈ dom)
    (hlocal : @hessianLocalNorm (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z)
      (-(ReasLib.secondDirectionalFDeriv ξ x h, 0)) ≤ compositionPotentialSigmaTwo Φ ξ x z h)
    (hξ_compat : IsBetaCompatibleWith Q₁ K F β ξ) (hx : x ∈ interior Q₁)
    (hdual : -∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x) ∈ ProperCone.innerDual (K : Set E₂)) :
    thirdDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x h ≤
      2 * (Real.sqrt (compositionPotentialSigmaOne Φ ξ x z h)) ^ 3 +
        3 * Real.sqrt (compositionPotentialSigmaOne Φ ξ x z h) *
          compositionPotentialSigmaTwo Φ ξ x z h +
        3 * (β : ℝ) * compositionPotentialSigmaTwo Φ ξ x z h * Real.sqrt (sigmaThree F x h) := by
  let l : E₂ × E₃ := (fderiv ℝ ξ x h, 0)
  have hξ3 : ContDiffAt ℝ 3 ξ x :=
    hξ_compat.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx)
  let group := L2Prod.normedAddCommGroupToProd E₂ E₃
  let space := L2Prod.normedSpaceToProd E₂ E₃ ℝ
  let innerSpace := L2Prod.innerProductSpaceToProd E₂ E₃
  let complete := L2Prod.completeSpaceToProd E₂ E₃
  have hopen := @IsSelfConcordantOnWith.isOpen_domain (E₂ × E₃)
    group innerSpace complete dom 1 Φ hΦ
  have hsmooth := @IsSelfConcordantOnWith.contDiffOn (E₂ × E₃)
    group innerSpace complete dom 1 Φ hΦ
  have hΦ3 := @ContDiffOn.contDiffAt ℝ _ (E₂ × E₃) group space
    ℝ _ _ dom Φ (ξ x, z) 3 hsmooth
    (@IsOpen.mem_nhds _ _ _ _ hopen hyz)
  have hpositive := @IsSelfConcordantOnWith.hessian_isPositive (E₂ × E₃)
    group innerSpace complete dom 1 Φ hΦ (ξ x, z) hyz
  have hline := @thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem (E₂ × E₃)
    (L2Prod.normedAddCommGroupToProd E₂ E₃) (L2Prod.normedSpaceToProd E₂ E₃ ℝ)
    dom Φ hopen hsmooth (ξ x, z) l hyz
  have hcubic := @IsSelfConcordantOnWith.third_deriv_bound (E₂ × E₃)
    group innerSpace complete dom 1 Φ hΦ (ξ x, z) hyz l
  have hpure := (le_abs_self _).trans hcubic
  simp only [ReasLib.thirdDirectionalFDeriv, ← hline] at hpure
  have hpure' :
      @thirdDirectionalDerivative (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
        (L2Prod.normedSpaceToProd E₂ E₃ ℝ) Φ (ξ x, z) l ≤
        2 * (Real.sqrt (compositionPotentialSigmaOne Φ ξ x z h)) ^ 3 := by
    rw [@hessianLocalNorm_def (E₂ × E₃) group innerSpace complete] at hpure
    simpa only [NNReal.coe_one, mul_one, compositionPotentialSigmaOne_def, l] using hpure
  have hcross := compositionPotential_cross_le_sigma hpositive hlocal
  dsimp only at hcross
  have hpair := compositionPotential_thirdD_pairing_le (h := h) hξ_compat hx hdual
  rw [compositionPotential_thirdDirectionalDerivative_eq hξ3 hΦ3]
  dsimp [l] at hpure'
  linarith [hpure', hcross, hpair]

end

end ConvexAnalysis
