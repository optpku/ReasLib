/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import ReasLib.Optimization.LineSearch.Ratio

public section

/-!
# Wolfe line-search conditions

This module models Wolfe conditions through endpoint directional derivatives.  The core API
therefore needs only a real module as its search space; Frechet derivatives and gradients are
provided by separate adapters.
-/

noncomputable section

universe u

namespace LineSearch.Wolfe

/-- Admissible coefficients for weak or strong Wolfe conditions. -/
structure Coefficients where
  c₁ : ℝ
  c₂ : ℝ
  c₁_pos : 0 < c₁
  c₁_lt_c₂ : c₁ < c₂
  c₂_lt_one : c₂ < 1

/-- Construct admissible Wolfe coefficients from their defining inequalities. -/
def Coefficients.of_bounds (c₁ c₂ : ℝ) (c₁_pos : 0 < c₁) (c₁_lt_c₂ : c₁ < c₂)
    (c₂_lt_one : c₂ < 1) : Coefficients :=
  { c₁, c₂, c₁_pos, c₁_lt_c₂, c₂_lt_one }

/-- The first coefficient in an admissible Wolfe pair is nonnegative. -/
theorem Coefficients.c₁_nonneg (p : Coefficients) : 0 ≤ p.c₁ :=
  p.c₁_pos.le

/-- The first coefficient in an admissible Wolfe pair is less than one. -/
theorem Coefficients.c₁_lt_one (p : Coefficients) : p.c₁ < 1 :=
  p.c₁_lt_c₂.trans p.c₂_lt_one

/-- The second coefficient in an admissible Wolfe pair is positive. -/
theorem Coefficients.c₂_pos (p : Coefficients) : 0 < p.c₂ :=
  p.c₁_pos.trans p.c₁_lt_c₂

/-- The second coefficient in an admissible Wolfe pair is nonnegative. -/
theorem Coefficients.c₂_nonneg (p : Coefficients) : 0 ≤ p.c₂ :=
  p.c₂_pos.le

/-- The scalar Armijo sufficient-decrease condition. -/
def IsArmijo (c₁ before after slope : ℝ) : Prop :=
  after ≤ before + c₁ * slope

/-- The scalar weak-Wolfe curvature condition. -/
def IsWeakCurvature (c₂ slope nextSlope : ℝ) : Prop :=
  c₂ * slope ≤ nextSlope

/-- The scalar strong-Wolfe curvature condition. -/
def IsStrongCurvature (c₂ slope nextSlope : ℝ) : Prop :=
  |nextSlope| ≤ c₂ * |slope|

/-- The scalar Armijo predicate unfolds to its defining inequality. -/
theorem isArmijo_iff {c₁ before after slope : ℝ} :
    IsArmijo c₁ before after slope ↔ after ≤ before + c₁ * slope :=
  Iff.rfl

/-- The scalar weak-curvature predicate unfolds to its defining inequality. -/
theorem isWeakCurvature_iff {c₂ slope nextSlope : ℝ} :
    IsWeakCurvature c₂ slope nextSlope ↔ c₂ * slope ≤ nextSlope :=
  Iff.rfl

/-- The scalar strong-curvature predicate unfolds to its defining inequality. -/
theorem isStrongCurvature_iff {c₂ slope nextSlope : ℝ} :
    IsStrongCurvature c₂ slope nextSlope ↔ |nextSlope| ≤ c₂ * |slope| :=
  Iff.rfl

/-- The Armijo step length `τ` is positive and the coefficient `c₁` lies in `(0, 1)`. -/
@[expose] def ArmijoStepBounds (τ c₁ : ℝ) : Prop :=
  0 < τ ∧ 0 < c₁ ∧ c₁ < 1

/-- A real line-search profile satisfies Armijo sufficient decrease at a positive step
`τ` when `0 < c₁ < 1` and `φ τ ≤ φ 0 + c₁ * τ * deriv φ 0`. -/
@[expose] def IsArmijoProfile (φ : ℝ → ℝ) (τ c₁ : ℝ) : Prop :=
  ArmijoStepBounds τ c₁ ∧ φ τ ≤ φ 0 + c₁ * τ * deriv φ 0

/-- Armijo sufficient decrease for a real profile is equivalent to the step and coefficient
bounds together with the Armijo inequality based at zero. -/
theorem IsArmijoProfile.iff {φ : ℝ → ℝ} {τ c₁ : ℝ} :
    IsArmijoProfile φ τ c₁ ↔
      ArmijoStepBounds τ c₁ ∧ φ τ ≤ φ 0 + c₁ * τ * deriv φ 0 :=
  Iff.rfl

/-- If the real profile `φ` has derivative `d₀` at zero, Armijo sufficient decrease is
equivalent to `τ > 0`, `0 < c₁ < 1`, and `φ τ ≤ φ 0 + c₁ * τ * d₀`. -/
theorem IsArmijoProfile.iff_hasDerivAt {φ : ℝ → ℝ} {τ c₁ d₀ : ℝ}
    (h0 : HasDerivAt φ d₀ 0) :
    IsArmijoProfile φ τ c₁ ↔
      ArmijoStepBounds τ c₁ ∧ φ τ ≤ φ 0 + c₁ * τ * d₀ := by
  rw [IsArmijoProfile.iff]
  simp [h0.deriv]

/-- An Armijo profile step has positive length and a coefficient in `(0, 1)`. -/
theorem IsArmijoProfile.bounds {φ : ℝ → ℝ} {τ c₁ : ℝ}
    (h : IsArmijoProfile φ τ c₁) : ArmijoStepBounds τ c₁ :=
  h.1

/-- An Armijo profile step satisfies the sufficient decrease inequality based at zero. -/
theorem IsArmijoProfile.le {φ : ℝ → ℝ} {τ c₁ : ℝ}
    (h : IsArmijoProfile φ τ c₁) :
    φ τ ≤ φ 0 + c₁ * τ * deriv φ 0 :=
  h.2

/-- The weak-curvature step length `τ` is positive and the coefficients satisfy
`c₁ < c₂` and `c₂ < 1`. -/
@[expose] def WeakCurvatureStepBounds (τ c₁ c₂ : ℝ) : Prop :=
  0 < τ ∧ c₁ < c₂ ∧ c₂ < 1

/-- A real line-search profile satisfies weak curvature at a positive step `τ` when
`c₁ < c₂`, `c₂ < 1`, and `c₂ * deriv φ 0 ≤ deriv φ τ`. -/
@[expose] def IsWeakCurvatureProfile (φ : ℝ → ℝ) (τ c₁ c₂ : ℝ) : Prop :=
  WeakCurvatureStepBounds τ c₁ c₂ ∧ c₂ * deriv φ 0 ≤ deriv φ τ

/-- Weak curvature for a real profile is equivalent to the step and coefficient bounds
together with the one-sided derivative inequality between zero and the step endpoint. -/
theorem IsWeakCurvatureProfile.iff {φ : ℝ → ℝ} {τ c₁ c₂ : ℝ} :
    IsWeakCurvatureProfile φ τ c₁ c₂ ↔
      WeakCurvatureStepBounds τ c₁ c₂ ∧ c₂ * deriv φ 0 ≤ deriv φ τ :=
  Iff.rfl

/-- If the real profile `φ` has derivatives `d₀` at zero and `dτ` at the step endpoint
`τ`, weak curvature is equivalent to `τ > 0`, `c₁ < c₂ < 1`, and `c₂ * d₀ ≤ dτ`. -/
theorem IsWeakCurvatureProfile.iff_hasDerivAt {φ : ℝ → ℝ} {τ c₁ c₂ d₀ dτ : ℝ}
    (h0 : HasDerivAt φ d₀ 0) (hτ : HasDerivAt φ dτ τ) :
    IsWeakCurvatureProfile φ τ c₁ c₂ ↔
      WeakCurvatureStepBounds τ c₁ c₂ ∧ c₂ * d₀ ≤ dτ := by
  rw [IsWeakCurvatureProfile.iff]
  simp [h0.deriv, hτ.deriv]

/-- A weak-curvature profile step has positive length and coefficients
satisfying `c₁ < c₂` and `c₂ < 1`. -/
theorem IsWeakCurvatureProfile.bounds {φ : ℝ → ℝ} {τ c₁ c₂ : ℝ}
    (h : IsWeakCurvatureProfile φ τ c₁ c₂) : WeakCurvatureStepBounds τ c₁ c₂ :=
  h.1

/-- At a weak-curvature profile step, the derivative at the endpoint is at least
`c₂` times the derivative at zero. -/
theorem IsWeakCurvatureProfile.le {φ : ℝ → ℝ} {τ c₁ c₂ : ℝ}
    (h : IsWeakCurvatureProfile φ τ c₁ c₂) :
    c₂ * deriv φ 0 ≤ deriv φ τ :=
  h.2

/-- The weak Wolfe conditions for a real line-search profile combine Armijo sufficient
decrease and weak curvature at the same step. -/
@[expose] def IsWeakProfile (φ : ℝ → ℝ) (τ c₁ c₂ : ℝ) : Prop :=
  IsArmijoProfile φ τ c₁ ∧ IsWeakCurvatureProfile φ τ c₁ c₂

/-- A weak Wolfe profile step satisfies the bounded Armijo sufficient decrease condition. -/
theorem IsWeakProfile.armijo {φ : ℝ → ℝ} {τ c₁ c₂ : ℝ}
    (h : IsWeakProfile φ τ c₁ c₂) : IsArmijoProfile φ τ c₁ :=
  h.1

/-- A weak Wolfe profile step satisfies the bounded weak-curvature condition. -/
theorem IsWeakProfile.weakCurvature {φ : ℝ → ℝ} {τ c₁ c₂ : ℝ}
    (h : IsWeakProfile φ τ c₁ c₂) : IsWeakCurvatureProfile φ τ c₁ c₂ :=
  h.2

/-- The weak Wolfe conditions for a real profile are equivalent to the conjunction of
Armijo sufficient decrease and weak curvature. -/
theorem IsWeakProfile.iff {φ : ℝ → ℝ} {τ c₁ c₂ : ℝ} :
    IsWeakProfile φ τ c₁ c₂ ↔ IsArmijoProfile φ τ c₁ ∧ IsWeakCurvatureProfile φ τ c₁ c₂ :=
  Iff.rfl

/-- A normalized objective decrease proves the scalar Armijo condition along a descent
direction. -/
theorem IsArmijo.of_decreaseRatio {c₁ before after slope : ℝ}
    (descent : slope < 0)
    (decrease : c₁ ≤ (before - after) / (-slope)) :
    IsArmijo c₁ before after slope := by
  apply armijo_of_decrease_ratio_lower_bound (neg_pos.mpr descent)
  · ring
  · exact decrease
  · exact le_rfl

/-- Multiplicative control of the next slope proves strong curvature. -/
theorem IsStrongCurvature.of_eq_mul {c₂ slope nextSlope ratio : ℝ}
    (next_eq : nextSlope = ratio * slope) (ratio_le : |ratio| ≤ c₂) :
    IsStrongCurvature c₂ slope nextSlope := by
  rw [IsStrongCurvature, next_eq, abs_mul]
  exact mul_le_mul_of_nonneg_right ratio_le (abs_nonneg slope)

/-- Strong curvature implies weak curvature along a nonascending direction. -/
theorem IsStrongCurvature.weak {c₂ slope nextSlope : ℝ}
    (h : IsStrongCurvature c₂ slope nextSlope) (descent : slope ≤ 0) :
    IsWeakCurvature c₂ slope nextSlope := by
  rw [IsStrongCurvature, abs_of_nonpos descent] at h
  rw [IsWeakCurvature]
  have lower : -|nextSlope| ≤ nextSlope := neg_abs_le nextSlope
  linarith

/-- A step satisfies the weak Wolfe conditions when its two endpoint line derivatives exist
and obey Armijo and weak curvature. -/
structure IsWeak {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : Coefficients) (f : E → ℝ) (x s : E) : Prop where
  lineDifferentiableAt : LineDifferentiableAt ℝ f x s
  lineDifferentiableAtNext : LineDifferentiableAt ℝ f (x + s) s
  armijo : IsArmijo p.c₁ (f x) (f (x + s)) (lineDeriv ℝ f x s)
  weakCurvature :
    IsWeakCurvature p.c₂ (lineDeriv ℝ f x s) (lineDeriv ℝ f (x + s) s)

/-- Construct a weak Wolfe certificate from endpoint differentiability and its two inequalities. -/
def IsWeak.of_fields {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : Coefficients) (f : E → ℝ) (x s : E)
    (lineDifferentiableAt : LineDifferentiableAt ℝ f x s)
    (lineDifferentiableAtNext : LineDifferentiableAt ℝ f (x + s) s)
    (armijo : IsArmijo p.c₁ (f x) (f (x + s)) (lineDeriv ℝ f x s))
    (weakCurvature :
      IsWeakCurvature p.c₂ (lineDeriv ℝ f x s) (lineDeriv ℝ f (x + s) s)) :
    IsWeak p f x s :=
  { lineDifferentiableAt, lineDifferentiableAtNext, armijo, weakCurvature }

/-- A step satisfies the strong Wolfe conditions when its two endpoint line derivatives exist
and obey Armijo and absolute curvature. -/
structure IsStrong {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : Coefficients) (f : E → ℝ) (x s : E) : Prop where
  lineDifferentiableAt : LineDifferentiableAt ℝ f x s
  lineDifferentiableAtNext : LineDifferentiableAt ℝ f (x + s) s
  armijo : IsArmijo p.c₁ (f x) (f (x + s)) (lineDeriv ℝ f x s)
  strongCurvature :
    IsStrongCurvature p.c₂ (lineDeriv ℝ f x s) (lineDeriv ℝ f (x + s) s)

/-- Construct a strong Wolfe certificate from endpoint differentiability and its two inequalities. -/
def IsStrong.of_fields {E : Type u} [AddCommGroup E] [Module ℝ E]
    (p : Coefficients) (f : E → ℝ) (x s : E)
    (lineDifferentiableAt : LineDifferentiableAt ℝ f x s)
    (lineDifferentiableAtNext : LineDifferentiableAt ℝ f (x + s) s)
    (armijo : IsArmijo p.c₁ (f x) (f (x + s)) (lineDeriv ℝ f x s))
    (strongCurvature :
      IsStrongCurvature p.c₂ (lineDeriv ℝ f x s) (lineDeriv ℝ f (x + s) s)) :
    IsStrong p f x s :=
  { lineDifferentiableAt, lineDifferentiableAtNext, armijo, strongCurvature }

/-- Certified endpoint line derivatives construct weak Wolfe satisfaction. -/
theorem IsWeak.ofHasLineDerivAt {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Coefficients} {f : E → ℝ} {x s : E} {slope nextSlope : ℝ}
    (atStart : HasLineDerivAt ℝ f slope x s)
    (atNext : HasLineDerivAt ℝ f nextSlope (x + s) s)
    (armijo : IsArmijo p.c₁ (f x) (f (x + s)) slope)
    (curvature : IsWeakCurvature p.c₂ slope nextSlope) :
    IsWeak p f x s := by
  refine {
    lineDifferentiableAt := atStart.lineDifferentiableAt
    lineDifferentiableAtNext := atNext.lineDifferentiableAt
    armijo := ?_
    weakCurvature := ?_
  }
  · simpa only [atStart.lineDeriv] using armijo
  · simpa only [atStart.lineDeriv, atNext.lineDeriv] using curvature

/-- Certified endpoint line derivatives construct strong Wolfe satisfaction. -/
theorem IsStrong.ofHasLineDerivAt {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Coefficients} {f : E → ℝ} {x s : E} {slope nextSlope : ℝ}
    (atStart : HasLineDerivAt ℝ f slope x s)
    (atNext : HasLineDerivAt ℝ f nextSlope (x + s) s)
    (armijo : IsArmijo p.c₁ (f x) (f (x + s)) slope)
    (curvature : IsStrongCurvature p.c₂ slope nextSlope) :
    IsStrong p f x s := by
  refine {
    lineDifferentiableAt := atStart.lineDifferentiableAt
    lineDifferentiableAtNext := atNext.lineDifferentiableAt
    armijo := ?_
    strongCurvature := ?_
  }
  · simpa only [atStart.lineDeriv] using armijo
  · simpa only [atStart.lineDeriv, atNext.lineDeriv] using curvature

/-- A weak Wolfe certificate transfers to a second objective that is line-differentiable
at both endpoints and has the same values and line derivatives there. -/
theorem IsWeak.congr_endpoints {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Coefficients} {f g : E → ℝ} {x s : E} (h : IsWeak p f x s)
    (hstart : LineDifferentiableAt ℝ g x s)
    (hnext : LineDifferentiableAt ℝ g (x + s) s)
    (hvalue_start : g x = f x)
    (hvalue_next : g (x + s) = f (x + s))
    (hline_start : lineDeriv ℝ g x s = lineDeriv ℝ f x s)
    (hline_next : lineDeriv ℝ g (x + s) s = lineDeriv ℝ f (x + s) s) :
    IsWeak p g x s := by
  refine {
    lineDifferentiableAt := hstart
    lineDifferentiableAtNext := hnext
    armijo := ?_
    weakCurvature := ?_ }
  · rw [hvalue_start, hvalue_next, hline_start]
    exact h.armijo
  · rw [hline_start, hline_next]
    exact h.weakCurvature

/-- A strong Wolfe certificate transfers to a second objective that is line-differentiable
at both endpoints and has the same values and line derivatives there. -/
theorem IsStrong.congr_endpoints {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Coefficients} {f g : E → ℝ} {x s : E} (h : IsStrong p f x s)
    (hstart : LineDifferentiableAt ℝ g x s)
    (hnext : LineDifferentiableAt ℝ g (x + s) s)
    (hvalue_start : g x = f x)
    (hvalue_next : g (x + s) = f (x + s))
    (hline_start : lineDeriv ℝ g x s = lineDeriv ℝ f x s)
    (hline_next : lineDeriv ℝ g (x + s) s = lineDeriv ℝ f (x + s) s) :
    IsStrong p g x s := by
  refine {
    lineDifferentiableAt := hstart
    lineDifferentiableAtNext := hnext
    armijo := ?_
    strongCurvature := ?_ }
  · rw [hvalue_start, hvalue_next, hline_start]
    exact h.armijo
  · rw [hline_start, hline_next]
    exact h.strongCurvature

/-- Strong Wolfe satisfaction becomes weak Wolfe satisfaction along a nonascending step. -/
theorem IsStrong.toWeak {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Coefficients} {f : E → ℝ} {x s : E} (h : IsStrong p f x s)
    (descent : lineDeriv ℝ f x s ≤ 0) : IsWeak p f x s where
  lineDifferentiableAt := h.lineDifferentiableAt
  lineDifferentiableAtNext := h.lineDifferentiableAtNext
  armijo := h.armijo
  weakCurvature := h.strongCurvature.weak descent

/-- Weak Wolfe curvature strictly increases a strictly negative endpoint slope. -/
theorem IsWeak.slope_lt_next {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Coefficients} {f : E → ℝ} {x s : E} (h : IsWeak p f x s)
    (descent : lineDeriv ℝ f x s < 0) :
    lineDeriv ℝ f x s < lineDeriv ℝ f (x + s) s := by
  have scaled : lineDeriv ℝ f x s < p.c₂ * lineDeriv ℝ f x s := by
    simpa only [one_mul] using mul_lt_mul_of_neg_right p.c₂_lt_one descent
  exact scaled.trans_le h.weakCurvature

/-- Along a descent step, weak Wolfe curvature makes the secant slope positive. -/
theorem IsWeak.secantSlope_pos {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Coefficients} {f : E → ℝ} {x s : E} (h : IsWeak p f x s)
    (descent : lineDeriv ℝ f x s < 0) :
    0 < lineDeriv ℝ f (x + s) s - lineDeriv ℝ f x s := by
  exact sub_pos.mpr (h.slope_lt_next descent)

end LineSearch.Wolfe

/-- The admissible Wolfe–Powell parameters satisfy `0 < ρ < σ < 1`. -/
class WolfePowellParameters (ρ σ : ℝ) : Prop where
  rho_pos : 0 < ρ
  rho_lt_sigma : ρ < σ
  sigma_lt_one : σ < 1

/-- Wolfe–Powell parameter admissibility is equivalent to the three strict inequalities
`0 < ρ`, `ρ < σ`, and `σ < 1`. -/
theorem wolfePowellParameters_iff {ρ σ : ℝ} :
    WolfePowellParameters ρ σ ↔ 0 < ρ ∧ ρ < σ ∧ σ < 1 := by
  constructor
  · intro h
    exact ⟨h.rho_pos, h.rho_lt_sigma, h.sigma_lt_one⟩
  · rintro ⟨hρ, hρσ, hσ⟩
    exact ⟨hρ, hρσ, hσ⟩

/-- The weak Wolfe–Powell rule for a real profile `φ` and a supplied slope function `φ'`
requires admissible coefficients, a positive step, Armijo sufficient decrease, and
the curvature inequality `σ * φ' 0 ≤ φ' α`. -/
structure WolfePowellCondition (φ φ' : ℝ → ℝ) (ρ σ α : ℝ) : Prop where
  parameters : WolfePowellParameters ρ σ
  step_pos : 0 < α
  sufficientDecrease : φ α ≤ φ 0 + ρ * α * φ' 0
  curvature : σ * φ' 0 ≤ φ' α

/-- Weak Wolfe–Powell acceptance is equivalent to parameter admissibility, step positivity,
Armijo sufficient decrease, and weak curvature for the supplied slopes. -/
theorem wolfePowellCondition_iff {φ φ' : ℝ → ℝ} {ρ σ α : ℝ} :
    WolfePowellCondition φ φ' ρ σ α ↔
      WolfePowellParameters ρ σ ∧
        0 < α ∧
        φ α ≤ φ 0 + ρ * α * φ' 0 ∧
        σ * φ' 0 ≤ φ' α := by
  constructor
  · intro h
    exact ⟨h.parameters, h.step_pos, h.sufficientDecrease, h.curvature⟩
  · rintro ⟨hparams, hα, hdec, hcurv⟩
    exact ⟨hparams, hα, hdec, hcurv⟩

/-- Admissible coefficients and a positive step give weak Wolfe–Powell acceptance when
scalar Armijo holds at the scaled initial slope `α * φ' 0` and weak curvature holds
at the supplied endpoint slopes. -/
def WolfePowellCondition.of_scalar_conditions {φ φ' : ℝ → ℝ} {ρ σ α : ℝ}
    (parameters : WolfePowellParameters ρ σ) (step_pos : 0 < α)
    (armijo : LineSearch.Wolfe.IsArmijo ρ (φ 0) (φ α) (α * φ' 0))
    (curvature : LineSearch.Wolfe.IsWeakCurvature σ (φ' 0) (φ' α)) :
    WolfePowellCondition φ φ' ρ σ α := by
  refine ⟨parameters, step_pos, ?_, LineSearch.Wolfe.isWeakCurvature_iff.mp curvature⟩
  simpa only [mul_assoc] using LineSearch.Wolfe.isArmijo_iff.mp armijo

/-- The strong Wolfe–Powell rule for a real profile `φ` and a supplied slope function `φ'`
requires admissible coefficients, a positive step, Armijo sufficient decrease, and
the signed curvature bound `|φ' α| ≤ -σ * φ' 0`. -/
structure StrongWolfeCondition (φ φ' : ℝ → ℝ) (ρ σ α : ℝ) : Prop where
  parameters : WolfePowellParameters ρ σ
  step_pos : 0 < α
  sufficientDecrease : φ α ≤ φ 0 + ρ * α * φ' 0
  strongCurvature : |φ' α| ≤ -σ * φ' 0

/-- Strong Wolfe–Powell acceptance is equivalent to parameter admissibility, step positivity,
Armijo sufficient decrease, and the signed strong-curvature bound for the supplied slopes. -/
theorem StrongWolfeCondition.iff {φ φ' : ℝ → ℝ} {ρ σ α : ℝ} :
    StrongWolfeCondition φ φ' ρ σ α ↔
      WolfePowellParameters ρ σ ∧
        0 < α ∧
        φ α ≤ φ 0 + ρ * α * φ' 0 ∧
        |φ' α| ≤ -σ * φ' 0 := by
  constructor
  · intro h
    exact ⟨h.parameters, h.step_pos, h.sufficientDecrease, h.strongCurvature⟩
  · rintro ⟨hparams, hα, hdec, hcurv⟩
    exact ⟨hparams, hα, hdec, hcurv⟩

/-- For a nonpositive initial slope, strong Wolfe–Powell acceptance is equivalent to
parameter admissibility, step positivity, Armijo sufficient decrease, and the
absolute-slope bound `|φ' α| ≤ σ * |φ' 0|`. -/
theorem StrongWolfeCondition.iff_abs
    {φ φ' : ℝ → ℝ} {ρ σ α : ℝ} (h_nonpos : φ' 0 ≤ 0) :
    StrongWolfeCondition φ φ' ρ σ α ↔
      WolfePowellParameters ρ σ ∧
        0 < α ∧
        φ α ≤ φ 0 + ρ * α * φ' 0 ∧
        |φ' α| ≤ σ * |φ' 0| := by
  constructor
  · intro h
    rcases StrongWolfeCondition.iff.mp h with ⟨hparams, hα, hdec, hcurv⟩
    refine ⟨hparams, hα, hdec, ?_⟩
    simpa [abs_of_nonpos h_nonpos, mul_neg, neg_mul] using hcurv
  · rintro ⟨hparams, hα, hdec, hcurv⟩
    refine StrongWolfeCondition.iff.mpr ?_
    refine ⟨hparams, hα, hdec, ?_⟩
    simpa [abs_of_nonpos h_nonpos, mul_neg, neg_mul] using hcurv

/-- For a nonpositive initial slope, admissible coefficients and a positive step give
strong Wolfe–Powell acceptance when scalar Armijo holds at `α * φ' 0` and scalar
strong curvature holds at the supplied endpoint slopes. -/
def StrongWolfeCondition.of_scalar_conditions {φ φ' : ℝ → ℝ} {ρ σ α : ℝ}
    (parameters : WolfePowellParameters ρ σ) (step_pos : 0 < α)
    (armijo : LineSearch.Wolfe.IsArmijo ρ (φ 0) (φ α) (α * φ' 0))
    (curvature : LineSearch.Wolfe.IsStrongCurvature σ (φ' 0) (φ' α))
    (h_nonpos : φ' 0 ≤ 0) : StrongWolfeCondition φ φ' ρ σ α := by
  refine (StrongWolfeCondition.iff_abs h_nonpos).mpr
    ⟨parameters, step_pos, ?_, LineSearch.Wolfe.isStrongCurvature_iff.mp curvature⟩
  simpa only [mul_assoc] using LineSearch.Wolfe.isArmijo_iff.mp armijo
