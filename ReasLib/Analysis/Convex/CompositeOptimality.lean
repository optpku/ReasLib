module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

public import ReasLib.Analysis.Convex.FirstOrder.Gradient
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-order optimality for convex sums

A feasible point minimizes the sum `f + Ψ` of two convex functions if and only if
the negative gradient of `f` belongs to the constrained subdifferential of `Ψ`.
Only `f` needs to be differentiable at the candidate minimizer. Equivalently,
the linearized change in `f` plus the change in `Ψ` is nonnegative toward every
feasible point.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 3.
-/

public section

open Filter Set
open scoped Gradient WithTopConvexAnalysis Topology

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace ConvexOn

variable {Q : Set E} {f Ψ : E → ℝ} {xStar g : E}

/-- For real-valued functions `f` and `Ψ` convex on `Q`, a feasible point `xStar` minimizes
`f + Ψ` on `Q` exactly when the negative of a gradient witness `g` for `f` at `xStar`
belongs to the constrained subdifferential of the `WithTop` lift of `Ψ` there. -/
theorem isMinOn_add_iff_neg_gradient_mem_constrainedSubdifferential
    (hf_conv : ConvexOn ℝ Q f) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hxStar : xStar ∈ Q) (hf_grad : HasGradientAt f g xStar) :
    IsMinOn (f + Ψ) Q xStar ↔
      -g ∈ ∂[Q] (fun x ↦ (Ψ x : WithTop ℝ))(xStar) := by
  rw [mem_constrainedSubdifferential_iff]
  constructor
  · intro hmin
    refine ⟨hxStar, by simp, ?_⟩
    intro x hx
    let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap xStar x
    let u : ℝ → ℝ := fun t ↦ f (γ t)
    let w : ℝ → ℝ := fun t ↦ u t + t * (Ψ x - Ψ xStar)
    have hγ_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ Q := by
      simpa [γ] using hf_conv.1.lineMap_mem hxStar hx ht
    have hu :
        HasDerivAt u (inner ℝ g (x - xStar)) 0 := by
      have hline : HasDerivAt γ (x - xStar) 0 := by
        exact AffineMap.hasDerivAt_lineMap
      have hgrad :
          HasFDerivAt f ((InnerProductSpace.toDual ℝ E) g) (γ 0) := by
        simpa [γ] using hf_grad.hasFDerivAt
      simpa only [u, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hgrad.comp_hasDerivAt 0 hline
    have hw : HasDerivAt w (inner ℝ g (x - xStar) + (Ψ x - Ψ xStar)) 0 :=
      hu.add (hasDerivAt_mul_const (x := (0 : ℝ)) (Ψ x - Ψ xStar))
    have hslope_nonneg :
        ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 ≤ t⁻¹ • (w (0 + t) - w 0) := by
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hmin_t : f xStar + Ψ xStar ≤ f (γ t) + Ψ (γ t) :=
        isMinOn_iff.mp hmin (γ t) (hγ_mem htIcc)
      have hΨ_t :
          Ψ (γ t) ≤ Ψ xStar + t * (Ψ x - Ψ xStar) := by
        have hconv_t :
            Ψ (γ t) ≤ (1 - t) * Ψ xStar + t * Ψ x := by
          simpa [γ, AffineMap.lineMap_apply_module] using
            hΨ_conv.2 hxStar hx (sub_nonneg.mpr ht.2) ht.1.le (by ring)
        linarith
      have hw0le : w 0 ≤ w t := by
        have hbound : f xStar ≤ u t + t * (Ψ x - Ψ xStar) := by
          change f xStar ≤ f (γ t) + t * (Ψ x - Ψ xStar)
          linarith
        simpa [w, u, γ] using hbound
      rw [zero_add, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hw0le)
    have hderiv_nonneg : 0 ≤ inner ℝ g (x - xStar) + (Ψ x - Ψ xStar) :=
      ge_of_tendsto hw.tendsto_slope_zero_right hslope_nonneg
    have hreal' : Ψ xStar - inner ℝ g (x - xStar) ≤ Ψ x := by
      linarith
    have hreal : Ψ xStar + inner ℝ (-g) (x - xStar) ≤ Ψ x := by
      simpa only [inner_neg_left, sub_eq_add_neg] using hreal'
    exact_mod_cast hreal
  · rintro ⟨-, -, hsub⟩
    have hgradWithin : HasGradientWithinAt f g Q xStar := by
      exact (hasGradientWithinAt_iff_hasFDerivWithinAt).2 hf_grad.hasFDerivAt.hasFDerivWithinAt
    refine isMinOn_iff.mpr ?_
    intro x hx
    have hf_lower :
        f xStar + inner ℝ g (x - xStar) ≤ f x := by
      exact hf_conv.lower_tangent_plane_of_hasGradientWithinAt xStar hxStar g hgradWithin x hx
    have hΨ_lower_cast :
        (((Ψ xStar + inner ℝ (-g) (x - xStar) : ℝ) : WithTop ℝ) ≤ (Ψ x : WithTop ℝ)) := by
      simpa only [ge_iff_le, WithTop.coe_add] using hsub hx
    have hΨ_lower :
        Ψ xStar + inner ℝ (-g) (x - xStar) ≤ Ψ x := by
      exact_mod_cast hΨ_lower_cast
    have hΨ_lower' :
        Ψ xStar - inner ℝ g (x - xStar) ≤ Ψ x := by
      simpa only [inner_neg_left, sub_eq_add_neg] using hΨ_lower
    change f xStar + Ψ xStar ≤ f x + Ψ x
    linarith

/-- For real-valued functions `f` and `Ψ` convex on `Q`, a feasible point `xStar` minimizes
`f + Ψ` on `Q` exactly when `⟪g, x - xStar⟫ + Ψ x ≥ Ψ xStar` for every `x ∈ Q`,
where `g` is a gradient witness for `f` at `xStar`. -/
theorem isMinOn_add_iff_variational_inequality_of_hasGradientAt
    (hf_conv : ConvexOn ℝ Q f) (hΨ_conv : ConvexOn ℝ Q Ψ)
    (hxStar : xStar ∈ Q) (hf_grad : HasGradientAt f g xStar) :
    IsMinOn (f + Ψ) Q xStar ↔
      ∀ x ∈ Q, inner ℝ g (x - xStar) + Ψ x ≥ Ψ xStar := by
  rw [hf_conv.isMinOn_add_iff_neg_gradient_mem_constrainedSubdifferential
    hΨ_conv hxStar hf_grad, mem_constrainedSubdifferential_iff]
  constructor
  · intro h x hx
    have hcast : Ψ xStar + inner ℝ (-g) (x - xStar) ≤ Ψ x := by
      exact WithTop.coe_le_coe.mp (by simpa only [WithTop.coe_add] using h.2.2 hx)
    have hineq : Ψ xStar + -inner ℝ g (x - xStar) ≤ Ψ x := by
      simpa only [inner_neg_left] using hcast
    linarith
  · intro h
    refine ⟨hxStar, by simp, ?_⟩
    intro x hx
    have hineq : inner ℝ g (x - xStar) + Ψ x ≥ Ψ xStar := h x hx
    have hreal : Ψ xStar + -inner ℝ g (x - xStar) ≤ Ψ x := by
      linarith
    have hcast : Ψ xStar + inner ℝ (-g) (x - xStar) ≤ Ψ x := by
      simpa only [inner_neg_left] using hreal
    exact_mod_cast hcast

/-- A feasible point `xStar` minimizes the sum of two real-valued convex functions `f` and
`Ψ` on `Q`, with `f` differentiable at `xStar`, exactly when
`⟪∇ f xStar, x - xStar⟫ + Ψ x ≥ Ψ xStar` for every `x ∈ Q`. -/
theorem isMinOn_add_iff_gradient_variational_inequality
    {Q : Set E} {f Ψ : E → ℝ}
    (hf_conv : ConvexOn ℝ Q f)
    (hΨ_conv : ConvexOn ℝ Q Ψ)
    {xStar : E} (hxStar : xStar ∈ Q) (hf_diff : DifferentiableAt ℝ f xStar) :
    IsMinOn (f + Ψ) Q xStar ↔
      ∀ x ∈ Q, inner ℝ (∇ f xStar) (x - xStar) + Ψ x ≥ Ψ xStar :=
  hf_conv.isMinOn_add_iff_variational_inequality_of_hasGradientAt hΨ_conv hxStar
    hf_diff.hasGradientAt

end ConvexOn

end
