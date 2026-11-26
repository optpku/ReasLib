module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Duality.AugmentedLagrangian
public import ReasLib.Optimization.EqualityConstrained.Regularity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped InnerProductSpace

namespace LALM

variable {n m : ℕ}

/-- The quadratic objective in the displacement for a fixed-penalty linearized augmented
Lagrangian step. It uses the objective gradient and the linearized constraint residual,
with a proximal term weighted by `β / 2`. -/
@[expose] noncomputable def stepModel
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gradient f x, p⟫_ℝ + ⟪multiplier, c x + fderiv ℝ c x p⟫_ℝ +
    (ρ / 2) * ‖c x + fderiv ℝ c x p‖ ^ 2 + (β / 2) * ‖p‖ ^ 2

/-- The LALM step model has the objective-gradient, linearized-constraint, penalty,
and proximal terms from its defining quadratic formula. -/
theorem stepModel_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n)) :
    stepModel f c ρ β x multiplier p =
      ⟪gradient f x, p⟫_ℝ + ⟪multiplier, c x + fderiv ℝ c x p⟫_ℝ +
        (ρ / 2) * ‖c x + fderiv ℝ c x p‖ ^ 2 + (β / 2) * ‖p‖ ^ 2 := rfl

/-- The gradient of the quadratic step model with respect
to its step argument. -/
@[expose] noncomputable def stepModelGradient
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient f x + EqualityConstrained.constraintGradient c x
    (multiplier + ρ • (c x + fderiv ℝ c x p)) + β • p

/-- The Fréchet derivative of the quadratic step model
is represented by its step gradient. -/
lemma hasFDerivAt_stepModel
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (stepModel f c ρ β x multiplier)
      (innerSL ℝ (stepModelGradient f c ρ β x multiplier p)) p := by
  -- Differentiate the affine constraint model once, then reuse it in both
  -- the multiplier and penalty terms.
  have haffine : HasFDerivAt
      (fun q ↦ c x + fderiv ℝ c x q) (fderiv ℝ c x) p := by
    fun_prop
  have hobjective : HasFDerivAt
      (fun q ↦ ⟪gradient f x, q⟫_ℝ) (innerSL ℝ (gradient f x)) p := by
    simpa only [coe_innerSL_apply] using (innerSL ℝ (gradient f x)).hasFDerivAt
  have hmultiplier : HasFDerivAt
      (fun q ↦ ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ)
      (innerSL ℝ (EqualityConstrained.constraintGradient c x multiplier)) p := by
    simpa only [Function.comp_def, innerSL_apply_apply,
      EqualityConstrained.constraintGradient_def, ContinuousLinearMap.innerSL_apply_comp] using
      (innerSL ℝ multiplier).hasFDerivAt.comp p haffine
  have hpenalty : HasFDerivAt
      (fun q ↦ (ρ / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2)
      ((ρ / 2) • 2 • innerSL ℝ (EqualityConstrained.constraintGradient c x
        (c x + fderiv ℝ c x p))) p := by
    simpa only [EqualityConstrained.constraintGradient_def,
      ContinuousLinearMap.innerSL_apply_comp] using
      haffine.norm_sq.const_mul (ρ / 2)
  have hproximal : HasFDerivAt (fun q ↦ (β / 2) * ‖q‖ ^ 2)
      ((β / 2) • 2 • innerSL ℝ p) p := by
    simpa only [id_eq,
      ContinuousLinearMap.comp_id] using (hasFDerivAt_id p).norm_sq.const_mul (β / 2)
  -- The sum rule now matches the stable gradient normal form.
  let modelDerivative : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ((innerSL ℝ (gradient f x) +
        innerSL ℝ (EqualityConstrained.constraintGradient c x multiplier)) +
      ((ρ / 2) • (2 • innerSL ℝ (EqualityConstrained.constraintGradient c x
        (c x + fderiv ℝ c x p))))) + ((β / 2) • (2 • innerSL ℝ p))
  have hsum : HasFDerivAt
      ((((fun q ↦ ⟪gradient f x, q⟫_ℝ) +
          fun q ↦ ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ) +
          fun q ↦ (ρ / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2) +
        fun q ↦ (β / 2) * ‖q‖ ^ 2) modelDerivative p := by
    simpa only [modelDerivative] using
      ((hobjective.add hmultiplier).add hpenalty).add hproximal
  have hderivativeEq : modelDerivative =
      innerSL ℝ (stepModelGradient f c ρ β x multiplier p) := by
    ext v
    simp only [stepModelGradient, map_add, map_smul, innerSL_apply_apply,
      add_apply, smul_apply, modelDerivative]
    ring
  have hfunctions : stepModel f c ρ β x multiplier =ᶠ[nhds p]
      (((fun q ↦ ⟪gradient f x, q⟫_ℝ) +
          fun q ↦ ⟪multiplier, c x + fderiv ℝ c x q⟫_ℝ) +
          fun q ↦ (ρ / 2) * ‖c x + fderiv ℝ c x q‖ ^ 2) +
        fun q ↦ (β / 2) * ‖q‖ ^ 2 := by
    filter_upwards with q
    exact stepModel_def f c ρ β x multiplier q
  have hstepModel : HasFDerivAt (stepModel f c ρ β x multiplier)
      modelDerivative p := hsum.congr_of_eventuallyEq hfunctions
  exact hstepModel.congr_fderiv hderivativeEq

/-- Every global minimizer of the quadratic step model
has zero step gradient. -/
lemma stepModelGradient_eq_zero_of_minimizes
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n))
    (hp : IsMinOn (stepModel f c ρ β x multiplier) Set.univ p) :
    stepModelGradient f c ρ β x multiplier p = 0 := by
  -- Fermat's rule kills the continuous linear derivative at a global minimizer.
  have hderiv : innerSL ℝ (stepModelGradient f c ρ β x multiplier p) = 0 :=
    (hp.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hasFDerivAt_stepModel f c ρ β x multiplier p)
  have hnormSq : ‖stepModelGradient f c ρ β x multiplier p‖ ^ 2 = 0 := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq,
      zero_apply] using congrArg
        (fun A ↦ A (stepModelGradient f c ρ β x multiplier p)) hderiv
  -- Vanishing squared norm identifies the gradient vector itself.
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormSq)

/-- Differences of step-model gradients pair with step
differences as the sum of the penalty and proximal quadratic forms. -/
lemma stepModelGradientPairing
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ β : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m))
    (p q : EuclideanSpace ℝ (Fin n)) :
    ⟪stepModelGradient f c ρ β x multiplier p -
        stepModelGradient f c ρ β x multiplier q, p - q⟫_ℝ =
      ρ * ‖fderiv ℝ c x (p - q)‖ ^ 2 + β * ‖p - q‖ ^ 2 := by
  -- Linearity cancels the constant gradient terms and exposes two self-pairings.
  have hgradientDiff :
      stepModelGradient f c ρ β x multiplier p -
          stepModelGradient f c ρ β x multiplier q =
        ρ • EqualityConstrained.constraintGradient c x (fderiv ℝ c x (p - q)) +
          β • (p - q) := by
    simp only [stepModelGradient, map_add, map_sub, map_smul]
    module
  rw [hgradientDiff, inner_add_left, inner_smul_left, inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply, star_trivial]

/-- The fixed-penalty augmented Lagrangian for an equality-constrained problem with a
Euclidean vector multiplier. It pairs the multiplier with the constraint residual and
penalizes the squared residual norm with weight `ρ / 2`. -/
@[expose] noncomputable def augmentedLagrangian
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f x + ⟪multiplier, c x⟫_ℝ + (ρ / 2) * ‖c x‖ ^ 2

@[inherit_doc augmentedLagrangian]
scoped[LALM] notation "ℒ[" f ", " c "; " ρ "](" x ", " multiplier ")" =>
  augmentedLagrangian f c ρ x multiplier

open scoped LALM

/-- The augmented Lagrangian is the objective plus the multiplier pairing and
quadratic constraint penalty. -/
theorem augmentedLagrangian_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    ℒ[f, c; ρ](x, multiplier) =
      f x + ⟪multiplier, c x⟫_ℝ + (ρ / 2) * ‖c x‖ ^ 2 := rfl

/-- With positive penalty and a bounded multiplier, the augmented Lagrangian on the
regularity region is bounded below by the objective lower bound minus the squared
multiplier bound divided by twice the penalty. -/
lemma augmentedLagrangian_lowerBound
    (h : EqualityConstrained.Regularity f c) (rho : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) (B : ℝ)
    (hrho : 0 < rho) (hx : x ∈ h.region)
    (hmultiplier : ‖multiplier‖ ≤ B) (hB : 0 ≤ B) :
    h.objectiveLower - B ^ 2 / (2 * rho) ≤
      ℒ[f, c; rho](x, multiplier) := by
  -- Cauchy–Schwarz controls the possibly negative multiplier pairing.
  have hinner : -(‖multiplier‖ * ‖c x‖) ≤ ⟪multiplier, c x⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm multiplier (c x))
  -- Young's inequality completes the square against the quadratic penalty.
  have hyoung :
      2 * ‖c x‖ * ‖multiplier‖ ≤
        rho * ‖c x‖ ^ 2 + rho⁻¹ * ‖multiplier‖ ^ 2 :=
    two_mul_le_add_mul_sq hrho
  have htwoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  have hyoungDivided := div_le_div_of_nonneg_right hyoung htwoNonneg
  have hyoungHalf :
      ‖multiplier‖ * ‖c x‖ ≤
        rho / 2 * ‖c x‖ ^ 2 + ‖multiplier‖ ^ 2 / (2 * rho) := by
    calc
      ‖multiplier‖ * ‖c x‖ = (2 * ‖c x‖ * ‖multiplier‖) / 2 := by ring
      _ ≤ (rho * ‖c x‖ ^ 2 + rho⁻¹ * ‖multiplier‖ ^ 2) / 2 :=
        hyoungDivided
      _ = rho / 2 * ‖c x‖ ^ 2 + ‖multiplier‖ ^ 2 / (2 * rho) := by
        field_simp [hrho.ne']
  have hmultiplierSq : ‖multiplier‖ ^ 2 ≤ B ^ 2 :=
    (sq_le_sq₀ (norm_nonneg multiplier) hB).2 hmultiplier
  have htwoRhoPos : 0 < 2 * rho := by positivity
  have hdiv :
      ‖multiplier‖ ^ 2 / (2 * rho) ≤ B ^ 2 / (2 * rho) :=
    (div_le_div_iff_of_pos_right htwoRhoPos).2 hmultiplierSq
  -- Combine the objective lower bound with the completed-square estimate.
  rw [augmentedLagrangian_def]
  have hobjective := h.objectiveLower_le x hx
  linarith

/-- The vector-multiplier augmented Lagrangian equals the continuous-dual augmented
Lagrangian evaluated at the linear functional given by inner product with the multiplier
in the first argument. -/
theorem augmentedLagrangian_eq_dual
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    augmentedLagrangian f c ρ x multiplier =
      _root_.augmentedLagrangian f c (innerSL ℝ multiplier) ρ x := rfl

end LALM

end
