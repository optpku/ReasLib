/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FirstOrder.Gradient
public import ReasLib.Data.EReal.Function
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith

/-!
# Composite linearization gaps

The composite linearization gap takes an extended-real supremum over
feasible comparison points of the reversed linear model plus the
regularizer difference. Using the gradient of the smooth term as the
linear model gives the total variation of the linear model.

A Hölder lower model bounds this gap by the objective gap to a feasible
minimizer plus a Hölder remainder at a uniform radius. For a convex
smooth term with a gradient within the feasible set, total variation
also bounds the objective gap from above.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*
  (2018), Chapter 6.
-/

@[expose] public section

noncomputable section

open scoped Gradient

universe u

namespace ReasLib.Optimization.Optimality

/-- The composite linearization gap at a feasible point `x : Q` for a continuous linear model
`g` and regularizer `Ψ` is the extended-real supremum over `y ∈ Q` of
`g (x - y) + Ψ x - Ψ y`, with the expression evaluated in `ℝ` before coercion. -/
def compositeLinearizationGap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (Ψ : E → ℝ) (g : StrongDual ℝ E) (x : Q) : EReal :=
  sSup ((fun y : E ↦ ((g ((x : E) - y) + Ψ x - Ψ y : ℝ) : EReal)) '' Q)

/-- The composite linearization gap is the supremum of the real affine-composite gaps,
coerced to `EReal`, over the feasible set `S`. -/
theorem compositeLinearizationGap_def {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (Ψ : E → ℝ) (g : StrongDual ℝ E) (x0 : S) :
    compositeLinearizationGap S Ψ g x0 =
      sSup ((fun x : E ↦ ((g (x0 - x) + Ψ x0 - Ψ x : ℝ) : EReal)) '' S) :=
  rfl

end ReasLib.Optimization.Optimality

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The total variation of the linear model at `x : Q` is the extended-real supremum over
`y ∈ Q` of `⟪∇ f(x), x - y⟫ + Ψ(x) - Ψ(y)`. The supremum may be `+∞` and is a maximum
when attained by a feasible point. -/
def linearModelTotalVariation (Q : Set E) (f Ψ : E → ℝ) : Q → EReal :=
  fun x ↦ ReasLib.Optimization.Optimality.compositeLinearizationGap Q Ψ
    (InnerProductSpace.toDualMap ℝ E (∇ f x)) x

namespace TotalVariationNotation

/- Notation for the total variation of the linear model at a feasible point, with the feasible
set and objective data displayed explicitly. -/
scoped notation:max "δ[" Q ", " f ", " Ψ "](" x:arg ")" =>
  linearModelTotalVariation Q f Ψ x

end TotalVariationNotation

open scoped TotalVariationNotation

/-- The pointwise real part of the total variation of the linear model. It agrees with the
real value of the gap when finite and is zero at either infinity. -/
abbrev linearModelTotalVariationReal (Q : Set E) (f Ψ : E → ℝ) : Q → ℝ :=
  extendedRealRealPart (linearModelTotalVariation Q f Ψ)

/-- The total variation of the linear model is the supremum of the affine linearization gap
with regularizer difference over all feasible points `y ∈ Q`. -/
theorem linearModelTotalVariation_def
    (Q : Set E) (f Ψ : E → ℝ) (x : Q) :
    δ[Q, f, Ψ](x) =
      sSup
        ((fun y : E ↦
            ((inner ℝ (∇ f x) ((x : E) - y) + Ψ x - Ψ y : ℝ) : EReal)) '' Q) := by
  unfold linearModelTotalVariation ReasLib.Optimization.Optimality.compositeLinearizationGap
  simp only [InnerProductSpace.toDualMap_apply_apply]

/-- Evaluating the real-valued total variation applies `EReal.toReal` to the extended-real
supremum at the same feasible point. -/
@[simp] theorem linearModelTotalVariationReal_def
    (Q : Set E) (f Ψ : E → ℝ) (x : Q) :
    linearModelTotalVariationReal Q f Ψ x = (δ[Q, f, Ψ](x)).toReal :=
  rfl

end

namespace ReasLib.Optimization.Optimality

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A Hölder affine lower model at `x0` on `S` bounds the reversed linearization
`g (x0 - x)` by the objective difference `f x0 - f x` plus the Hölder remainder
`Gv * ‖x - x0‖ ^ (1 + ν) / (1 + ν)` at every feasible point `x`. -/
def HasHolderLowerModelOn
    (S : Set E) (f : E → ℝ) (x0 : E) (g : StrongDual ℝ E) (Gv ν : ℝ) : Prop :=
  ∀ ⦃x : E⦄, x ∈ S →
    g (x0 - x) ≤
      f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν)

/-- At a feasible point, a Hölder lower model bounds the reversed linearization by
the objective difference plus the pointwise Hölder remainder. -/
theorem HasHolderLowerModelOn.sub_le
    {S : Set E} {f : E → ℝ} {x0 : E} {g : StrongDual ℝ E} {Gv ν : ℝ}
    (hmodel : HasHolderLowerModelOn S f x0 g Gv ν) {x : E} (hx : x ∈ S) :
    g (x0 - x) ≤
      f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) :=
  hmodel hx

variable {S : Set E} {f Ψ : E → ℝ} {x0 : S} {g : StrongDual ℝ E} {Gv ν : ℝ}

/-- A Hölder affine lower model at `x0` bounds the composite linearization gap by the
extended-real supremum of the Hölder upper-gap expression over `S`, including the
regularizer difference `Ψ x0 - Ψ x` at each feasible point `x`. -/
theorem compositeLinearizationGap_le_holderUpperGapSup
    (hmodel : HasHolderLowerModelOn S f x0 g Gv ν) :
    compositeLinearizationGap S Ψ g x0 ≤
      sSup
        ((fun x : E ↦
            ((f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) + Ψ x0 - Ψ x : ℝ) :
              EReal)) '' S) := by
  rw [compositeLinearizationGap_def]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  have hpoint_real :
      g (x0 - x) + Ψ x0 - Ψ x ≤
        f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) + Ψ x0 - Ψ x := by
    linarith [hmodel.sub_le hx]
  exact (EReal.coe_le_coe_iff.mpr hpoint_real).trans (le_sSup (Set.mem_image_of_mem _ hx))

/-- For a Hölder lower model with nonnegative coefficient and positive exponent, each
feasible upper-gap term is bounded by the composite objective gap at a feasible minimizer
plus the Hölder remainder at a uniform radius `D` around `x0`. -/
theorem holderUpperGap_le_optimalityGap_add_holderError
    (_hmodel : HasHolderLowerModelOn S f x0 g Gv ν)
    {xStar : S} (hxStar : IsMinOn (fun x : S ↦ f x + Ψ x) Set.univ xStar)
    {D : ℝ} (hGv : 0 ≤ Gv) (hν : 0 < 1 + ν)
    (hdiam : ∀ ⦃x : E⦄, x ∈ S → ‖x - x0‖ ≤ D)
    {x : E} (hx : x ∈ S) :
    f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) + Ψ x0 - Ψ x ≤
      (f x0 + Ψ x0) - (f xStar + Ψ xStar) + Gv * Real.rpow D (1 + ν) / (1 + ν) := by
  have hmin : f xStar + Ψ xStar ≤ f x + Ψ x := (isMinOn_univ_iff.mp hxStar) ⟨x, hx⟩
  have hrpow_le : Real.rpow ‖x - x0‖ (1 + ν) ≤ Real.rpow D (1 + ν) :=
    Real.rpow_le_rpow (norm_nonneg _) (hdiam hx) hν.le
  have hrem :
      Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) ≤
        Gv * Real.rpow D (1 + ν) / (1 + ν) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hGv) hν.le
  linarith

/-- A Hölder lower model with nonnegative coefficient and positive exponent bounds the
composite linearization gap at `x0` by the composite objective gap to a feasible minimizer
plus the Hölder remainder at a uniform radius `D` around `x0`. -/
theorem compositeLinearizationGap_le_optimalityGap_add_holderError
    (hmodel : HasHolderLowerModelOn S f x0 g Gv ν)
    {xStar : S} (hxStar : IsMinOn (fun x : S ↦ f x + Ψ x) Set.univ xStar)
    {D : ℝ} (hGv : 0 ≤ Gv) (hν : 0 < 1 + ν)
    (hdiam : ∀ ⦃x : E⦄, x ∈ S → ‖x - x0‖ ≤ D) :
    compositeLinearizationGap S Ψ g x0 ≤
      (((f x0 + Ψ x0) - (f xStar + Ψ xStar) +
          Gv * Real.rpow D (1 + ν) / (1 + ν) : ℝ) : EReal) := by
  refine (compositeLinearizationGap_le_holderUpperGapSup (Ψ := Ψ) hmodel).trans ?_
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mpr
    (holderUpperGap_le_optimalityGap_add_holderError hmodel hxStar hGv hν hdiam hx)

variable [CompleteSpace E]

open scoped Gradient TotalVariationNotation

/-- Total variation of the linear model equals the composite linearization gap for the
continuous linear functional corresponding to the gradient of `f` at `x0`. -/
theorem linearModelTotalVariation_eq_compositeLinearizationGap
    (S : Set E) (f Ψ : E → ℝ) (x0 : S) :
    δ[S, f, Ψ](x0) =
      compositeLinearizationGap S Ψ (InnerProductSpace.toDualMap ℝ E (∇ f x0)) x0 :=
  rfl

/-- A Hölder lower model given by the gradient at `x0` bounds total variation of the linear
model by the extended-real supremum of the Hölder upper-gap expression over `S`. -/
theorem linearModelTotalVariation_le_holderUpperGapSup
    {S : Set E} {f Ψ : E → ℝ} {x0 : S} {Gv ν : ℝ}
    (hmodel :
      HasHolderLowerModelOn S f x0 (InnerProductSpace.toDualMap ℝ E (∇ f x0)) Gv ν) :
    δ[S, f, Ψ](x0) ≤
      sSup
        ((fun x : E ↦
            ((f x0 - f x + Gv * Real.rpow ‖x - x0‖ (1 + ν) / (1 + ν) + Ψ x0 - Ψ x : ℝ) :
              EReal)) '' S) := by
  rw [linearModelTotalVariation_eq_compositeLinearizationGap]
  exact compositeLinearizationGap_le_holderUpperGapSup hmodel

/-- A Hölder lower model given by the gradient at `x0`, with nonnegative coefficient and
positive exponent, bounds total variation of the linear model by the composite objective
gap to a feasible minimizer plus the Hölder remainder at a uniform radius `D`. -/
theorem linearModelTotalVariation_le_optimalityGap_add_holderError
    {S : Set E} {f Ψ : E → ℝ} {x0 : S} {Gv ν : ℝ}
    (hmodel :
      HasHolderLowerModelOn S f x0 (InnerProductSpace.toDualMap ℝ E (∇ f x0)) Gv ν)
    {xStar : S} (hxStar : IsMinOn (fun x : S ↦ f x + Ψ x) Set.univ xStar)
    {D : ℝ} (hGv : 0 ≤ Gv) (hν : 0 < 1 + ν)
    (hdiam : ∀ ⦃x : E⦄, x ∈ S → ‖x - x0‖ ≤ D) :
    δ[S, f, Ψ](x0) ≤
      (((f x0 + Ψ x0) - (f xStar + Ψ xStar) +
          Gv * Real.rpow D (1 + ν) / (1 + ν) : ℝ) : EReal) := by
  rw [linearModelTotalVariation_eq_compositeLinearizationGap]
  exact compositeLinearizationGap_le_optimalityGap_add_holderError hmodel hxStar hGv hν hdiam

/-- If `f` is convex on `Q` and its gradient at a feasible point `x` is also a gradient
within `Q`, the extended-real total variation of the linear model at `x` bounds the
composite objective gap to any feasible minimizer `xStar` of `f + Ψ`. This gap is
nonnegative in `ℝ`. -/
theorem linearModelTotalVariation_ge_objectiveGap_and_nonneg
    {Q : Set E} {f Ψ : E → ℝ}
    (hf_conv : ConvexOn ℝ Q f) (x xStar : Q)
    (hf_grad : HasGradientWithinAt f (∇ f x) Q x)
    (hxMin : IsMinOn (fun y : Q ↦ f y + Ψ y) Set.univ xStar) :
    δ[Q, f, Ψ](x) ≥ (((f x + Ψ x) - (f xStar + Ψ xStar) : ℝ) : EReal) ∧
      0 ≤ (f x + Ψ x) - (f xStar + Ψ xStar) := by
  constructor
  · have hgap_real :
        (f x + Ψ x) - (f xStar + Ψ xStar) ≤
          inner ℝ (∇ f x) ((x : E) - xStar) + Ψ x - Ψ xStar := by
      have htangent :=
        hf_conv.lower_tangent_plane_of_hasGradientWithinAt (x : E) x.property (∇ f x) hf_grad
          (xStar : E) xStar.property
      have hsub : ((xStar : E) - x) = -((x : E) - xStar) := by
        rw [neg_sub]
      rw [hsub, inner_neg_right] at htangent
      linarith
    have hcomparison :
        ((inner ℝ (∇ f x) ((x : E) - xStar) + Ψ x - Ψ xStar : ℝ) : EReal) ≤
          δ[Q, f, Ψ](x) := by
      rw [linearModelTotalVariation_def Q f Ψ x]
      exact le_sSup ⟨(xStar : E), xStar.property, rfl⟩
    exact (EReal.coe_le_coe_iff.mpr hgap_real).trans hcomparison
  · exact sub_nonneg.mpr (isMinOn_univ_iff.mp hxMin x)

end ReasLib.Optimization.Optimality
