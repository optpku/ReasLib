/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ConeCompositionBarrier
public import ReasLib.Analysis.Convex.CompositionPotential
public import ReasLib.Analysis.Convex.SelfConcordance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Second derivative of a cone composition barrier

With the second coordinate held fixed, the second directional derivative splits
into an outer Hessian term, a partial gradient pairing with the second derivative
of the inner map, and β³ times the squared Hessian local norm of the base barrier.
For β ≥ 1 the resulting sum with β² in place of β³ is a lower bound.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

namespace ConvexAnalysis

noncomputable section

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

section SliceDecomposition

variable [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

variable (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
  (x : E₁) (z : E₃) (h : E₁)

/-- For a standard self-concordant `F` and `C²` maps `ξ` and `Φ` at the indicated points,
the second directional derivative of the fixed-`z` composed barrier at `x ∈ dom` is
the second directional derivative of the composition potential plus `β^3 σ₃`, where
`σ₃ = sigmaThree F x h` is the squared Hessian local norm of the direction `h`. -/
theorem coneBarrier_slice_d2_eq_potential_add_sigmaThree
    {dom : Set E₁}
    (hF_self : IsStandardSelfConcordantOn dom F) (hx : x ∈ dom)
    (hξ : ContDiffAt ℝ 2 ξ x) (hΦ : ContDiffAt ℝ 2 Φ (ξ x, z)) :
    secondDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h =
      secondDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x h +
        (β : ℝ) ^ 3 * sigmaThree F x h := by
  have hF_sigma : secondDirectionalDerivative F x h = sigmaThree F x h :=
    (secondDirectionalDerivative_eq_hessian_quadratic_form_of_mem
      hF_self.isOpen_domain hF_self.contDiffOn hx).trans
        (sigmaThree_eq_inner_hessian F x h (hF_self.hessian_posSemidef hx h)).symm
  let ψ : E₁ → ℝ := fun x' ↦ compositionPotential Φ ξ (x', z)
  have hψ : ContDiffAt ℝ 2 ψ x := hΦ.comp x (hξ.prodMk contDiffAt_const)
  have hline : ContDiffAt ℝ 2 (fun t : ℝ ↦ x + t • h) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hψ_slice : ContDiffAt ℝ 2 (directionalSlice ψ x h) 0 := by
    have hψ' : ContDiffAt ℝ 2 ψ ((fun t : ℝ ↦ x + t • h) 0) := by
      simpa using hψ
    exact ContDiffAt.comp (g := ψ) (f := fun t : ℝ ↦ x + t • h) 0 hψ' hline
  have hF2 : ContDiffAt ℝ 2 F x := by
    have hF3 : ContDiffAt ℝ 3 F x :=
      hF_self.contDiffOn.contDiffAt (hF_self.isOpen_domain.mem_nhds hx)
    exact hF3.of_le (by norm_num)
  have hF_slice : ContDiffAt ℝ 2 (directionalSlice F x h) 0 := by
    have hF' : ContDiffAt ℝ 2 F ((fun t : ℝ ↦ x + t • h) 0) := by
      simpa using hF2
    exact hF'.comp 0 hline
  let g : ℝ → ℝ := ((β : ℝ) ^ 3) • directionalSlice F x h
  have hg : ContDiffAt ℝ 2 g 0 := by
    exact ContDiffAt.const_smul ((β : ℝ) ^ 3) hF_slice
  have hslice : directionalSlice (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h =
      directionalSlice ψ x h + g := by
    funext t
    simp [g, ψ, directionalSlice, smul_eq_mul]
  rw [secondDirectionalDerivative, hslice, iteratedDeriv_add hψ_slice hg]
  simp only [g, iteratedDeriv_const_smul_field]
  rw [show iteratedDeriv 2 (directionalSlice F x h) 0 = secondDirectionalDerivative F x h by
    rfl]
  rw [hF_sigma]
  rfl

end SliceDecomposition

section SigmaTheorems

variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]

variable (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
  (x : E₁) (z : E₃) (h : E₁)

/-- If `F` is standard self-concordant on `dom`, `x ∈ dom`, and `ξ` and `Φ` are `C²` at the
indicated points, the fixed-`z` composed barrier satisfies `D₂ = σ₁ + σ₂ + β^3 σ₃`.
The first two terms are the ambient Hessian and slice gradient contributions of the
composition potential, and `σ₃` is the squared Hessian local norm for `F`. -/
theorem coneBarrier_slice_d2_eq_sigmaSum
    {dom : Set E₁}
    (hF_self : IsStandardSelfConcordantOn dom F) (hx : x ∈ dom)
    (hξ : ContDiffAt ℝ 2 ξ x) (hΦ : ContDiffAt ℝ 2 Φ (ξ x, z)) :
    secondDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h =
      compositionPotentialSigmaOne Φ ξ x z h +
        compositionPotentialSigmaTwo Φ ξ x z h +
          ((β : ℝ) ^ 3) * sigmaThree F x h := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₃
  have hΦlp : ContDiffAt ℝ 2 (Φ ∘ WithLp.ofLp) (WithLp.toLp 2 (ξ x, z)) :=
    hΦ.comp (WithLp.toLp 2 (ξ x, z)) e.contDiff.contDiffAt
  have hslice :=
    coneBarrier_slice_d2_eq_potential_add_sigmaThree
      F Φ ξ β x z h hF_self hx hξ hΦ
  rw [hslice]
  rw [compositionPotential_secondDirectionalDerivative_eq_sigmaSum hξ hΦlp]

/-- With standard self-concordance of `F` on `dom`, `x ∈ dom`, and the indicated `C²`
regularity of `ξ` and `Φ`, the condition `β ≥ 1` yields the fixed-`z` lower bound
`σ₁ + σ₂ + β^2 σ₃ ≤ D₂`, where
`D₂ = secondDirectionalDerivative (fun x' ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h`
and `σ₃ = sigmaThree F x h`. -/
theorem coneBarrier_slice_d2_ge_sigmaSum_add_betaSq_sigmaThree
    {dom : Set E₁}
    (hF_self : IsStandardSelfConcordantOn dom F) (hx : x ∈ dom)
    (hξ : ContDiffAt ℝ 2 ξ x) (hΦ : ContDiffAt ℝ 2 Φ (ξ x, z))
    (hβ : 1 ≤ β) :
    compositionPotentialSigmaOne Φ ξ x z h +
        compositionPotentialSigmaTwo Φ ξ x z h +
          ((β : ℝ) ^ 2) * sigmaThree F x h ≤
      secondDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h := by
  rw
    [coneBarrier_slice_d2_eq_sigmaSum
      F Φ ξ β x z h hF_self hx hξ hΦ]
  have hβ_real : (1 : ℝ) ≤ (β : ℝ) := by
    exact_mod_cast hβ
  have hβsq : (β : ℝ) ^ 2 ≤ (β : ℝ) ^ 3 := by
    rw [pow_succ (β : ℝ) 2]
    exact le_mul_of_one_le_right (sq_nonneg (β : ℝ)) hβ_real
  have hmul :
      ((β : ℝ) ^ 2) * sigmaThree F x h ≤ ((β : ℝ) ^ 3) * sigmaThree F x h :=
    mul_le_mul_of_nonneg_right hβsq (sigmaThree_nonneg F x h)
  exact add_le_add_right hmul _

end SigmaTheorems

end

end ConvexAnalysis
