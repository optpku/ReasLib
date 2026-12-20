/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedGradient.Recurrence
public import ReasLib.Optimization.Algorithms.GradientDescent.Descent
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-I fixed-step accelerated gradient

The trajectory takes a gradient step of size `1 / L` from each
interpolation point. The interpolation coefficient is the positive root
of the estimating-sequence curvature equation. For positive initial
curvature and `0 ≤ μ < L`, every coefficient lies in `(0, 1)`, and the
iterates, centers and curvatures satisfy the accelerated recurrence.
An `L`-Lipschitz gradient yields the corresponding objective descent
inequality.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 2.
-/

public section

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The plus-branch formula for the optimal-method quadratic equation
`L * α^2 = (1 - α) * γ + α * μ`. It gives the positive root when `L > 0` and `γ > 0`. -/
@[expose] def constantStepSchemeIAlphaNext
    (L mu gamma : ℝ) : ℝ :=
  ((mu - gamma) + Real.sqrt ((gamma - mu) ^ (2 : ℕ) + 4 * L * gamma)) / (2 * L)

/-- Under `L > 0` and `γ > 0`, the canonical root satisfies the defining optimal-method equation.
-/
theorem constantStepSchemeIAlphaNext_satisfies_equation
    {L mu gamma : ℝ}
    (hL : 0 < L) (hgamma : 0 < gamma) :
    L * constantStepSchemeIAlphaNext L mu gamma ^ (2 : ℕ) =
      (1 - constantStepSchemeIAlphaNext L mu gamma) * gamma +
        constantStepSchemeIAlphaNext L mu gamma * mu := by
  let a := constantStepSchemeIAlphaNext L mu gamma
  let d : ℝ := (gamma - mu) ^ (2 : ℕ) + 4 * L * gamma
  have hd : 0 ≤ d := by
    dsimp [d]
    exact add_nonneg (sq_nonneg _) (by positivity)
  have hden : 0 < 2 * L := by positivity
  have ha : a * (2 * L) = mu - gamma + Real.sqrt d := by
    exact div_mul_cancel₀ _ hden.ne'
  have hs : (a * (2 * L) + gamma - mu) ^ 2 = d := by
    rw [ha, show mu - gamma + Real.sqrt d + gamma - mu = Real.sqrt d by ring]
    exact Real.sq_sqrt hd
  change L * a ^ 2 = (1 - a) * gamma + a * mu
  have hfactor : 4 * L * (L * a ^ 2 - ((1 - a) * gamma + a * mu)) = 0 := by
    calc
      _ = (a * (2 * L) + gamma - mu) ^ 2 - d := by
        dsimp [d]
        ring
      _ = 0 := sub_eq_zero.mpr hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by positivity))

/-- The canonical root is positive whenever `L > 0` and `γ > 0`. -/
theorem constantStepSchemeIAlphaNext_pos
    {L mu gamma : ℝ}
    (hL : 0 < L) (hgamma : 0 < gamma) :
    0 < constantStepSchemeIAlphaNext L mu gamma := by
  unfold constantStepSchemeIAlphaNext
  set d : ℝ := (gamma - mu) ^ (2 : ℕ) + 4 * L * gamma
  have hsq : (gamma - mu) ^ (2 : ℕ) < d := by
    dsimp [d]
    linarith [show 0 < 4 * L * gamma by positivity]
  have hsqrt : |gamma - mu| < Real.sqrt d := by
    have hsqrt := Real.sqrt_lt_sqrt (show 0 ≤ (gamma - mu) ^ (2 : ℕ) by positivity) hsq
    simpa [Real.sqrt_sq_eq_abs] using hsqrt
  have hnum : 0 < (mu - gamma) + Real.sqrt d := by
    have hbound : gamma - mu < Real.sqrt d :=
      lt_of_le_of_lt (le_abs_self (gamma - mu)) hsqrt
    linarith
  have hden : 0 < 2 * L := by
    positivity
  exact div_pos hnum hden

namespace ReasLib.Optimization.FixedStepAcceleratedGradient

/-- If `L > 0`, `μ < L`, and `γ > 0`, the canonical root lies below `1`. -/
theorem alphaNext_lt_one
    {L mu gamma : ℝ}
    (hL : 0 < L) (hmu : mu < L) (hgamma : 0 < gamma) :
    constantStepSchemeIAlphaNext L mu gamma < 1 := by
  unfold constantStepSchemeIAlphaNext
  set d : ℝ := (gamma - mu) ^ (2 : ℕ) + 4 * L * gamma
  have hd : 0 ≤ d := by
    dsimp [d]
    exact add_nonneg (sq_nonneg _) (by positivity)
  have hright : 0 < 2 * L + gamma - mu := by linarith
  have hgap : 0 < 4 * L * (L - mu) := mul_pos (by positivity) (sub_pos.mpr hmu)
  have hsq : d < (2 * L + gamma - mu) ^ (2 : ℕ) := by
    dsimp [d]
    nlinarith only [hgap]
  have hsqrt : Real.sqrt d < 2 * L + gamma - mu := by
    simpa only [Real.sqrt_sq hright.le] using Real.sqrt_lt_sqrt hd hsq
  have hden : 0 < 2 * L := by
    positivity
  rw [div_lt_iff₀ hden]
  linarith

end ReasLib.Optimization.FixedStepAcceleratedGradient

/-- Under `L > 0`, `μ < L`, and `γ > 0`, the canonical root belongs to `(0, 1)`. -/
theorem constantStepSchemeIAlphaNext_mem_Ioo
    {L mu gamma : ℝ}
    (hL : 0 < L) (hmu : mu < L) (hgamma : 0 < gamma) :
    constantStepSchemeIAlphaNext L mu gamma ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨constantStepSchemeIAlphaNext_pos hL hgamma,
    ReasLib.Optimization.FixedStepAcceleratedGradient.alphaNext_lt_one hL hmu hgamma⟩

namespace ReasLib.Optimization.FixedStepAcceleratedGradient

private def alphaState
    (L mu : ℝ) (state : E × E × ℝ) : ℝ :=
  constantStepSchemeIAlphaNext L mu state.2.2

private def gammaNextState
    (L mu : ℝ) (state : E × E × ℝ) : ℝ :=
  L * alphaState L mu state ^ (2 : ℕ)

private def yState
    (L mu : ℝ) (state : E × E × ℝ) : E :=
  let xk := state.1
  let vk := state.2.1
  let gammak := state.2.2
  let alphak := alphaState L mu state
  let gammaNext := gammaNextState L mu state
  (1 / (gammak + alphak * mu)) •
    ((alphak * gammak) • vk + gammaNext • xk)

private def step
    (f : E → ℝ) (L mu : ℝ) (state : E × E × ℝ) : E × E × ℝ :=
  let vk := state.2.1
  let gammak := state.2.2
  let alphak := alphaState L mu state
  let gammaNext := gammaNextState L mu state
  let yk := yState L mu state
  let xNext := yk - (1 / L) • ∇ f yk
  let vNext :=
    (1 / gammaNext) •
      (((1 - alphak) * gammak) • vk +
        (alphak * mu) • yk -
        alphak • ∇ f yk)
  (xNext, vNext, gammaNext)

/-- The type-I fixed-step accelerated gradient trajectory. The recursive state
`(x_k, v_k, γ_k)` starts at `(x₀, x₀, γ₀)`. At each step the coefficient `α_k` is
computed from the curvature, and the interpolation point `y_k` determines the gradient step. -/
noncomputable def trajectory
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) :
    ℕ → E × E × ℝ
  | 0 => (x0, x0, gamma0)
  | k + 1 => step f L mu (trajectory f L mu x0 gamma0 k)

/-- The main iterate `x_k` of the fixed-step trajectory. -/
@[expose] noncomputable def x
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) :
    ℕ → E :=
  fun k ↦ (trajectory f L mu x0 gamma0 k).1

/-- The estimating-sequence centers `v_k` of the fixed-step trajectory. -/
@[expose] noncomputable def v
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) :
    ℕ → E :=
  fun k ↦ (trajectory f L mu x0 gamma0 k).2.1

/-- The curvature sequence `γ_k` of the fixed-step trajectory. -/
@[expose] noncomputable def gamma
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) :
    ℕ → ℝ :=
  fun k ↦ (trajectory f L mu x0 gamma0 k).2.2

/-- The interpolation coefficient `α_k` given by the plus-branch formula for the quadratic
curvature equation at `γ_k`. -/
noncomputable def alpha
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) :
    ℕ → ℝ :=
  fun k ↦ alphaState L mu (trajectory f L mu x0 gamma0 k)

/-- The interpolation points `y_k` of the fixed-step trajectory. -/
noncomputable def y
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ) :
    ℕ → E :=
  fun k ↦ yState L mu (trajectory f L mu x0 gamma0 k)

section Trajectory

variable (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ)

/-- The main iterate starts at the prescribed point `x₀`. -/
@[simp] theorem x_zero :
    x f L mu x0 gamma0 0 = x0 := by
  rfl

/-- The estimating-sequence center starts at the prescribed point `x₀`. -/
@[simp] theorem v_zero :
    v f L mu x0 gamma0 0 = x0 := by
  rfl

/-- The curvature starts at the prescribed value `γ₀`. -/
@[simp] theorem gamma_zero :
    gamma f L mu x0 gamma0 0 = gamma0 := by
  rfl

/-- The coefficient is computed by the scalar root formula at the current curvature. -/
@[simp] theorem alpha_eq
    (k : ℕ) :
    alpha f L mu x0 gamma0 k = constantStepSchemeIAlphaNext L mu (gamma f L mu x0 gamma0 k) := by
  rfl

/-- The interpolation point scales the weighted sum of the current center and iterate
by the reciprocal of `γ_k + α_k * μ`. -/
theorem y_eq
    (k : ℕ) :
    y f L mu x0 gamma0 k =
      (1 / (gamma f L mu x0 gamma0 k + alpha f L mu x0 gamma0 k * mu)) •
        ((alpha f L mu x0 gamma0 k * gamma f L mu x0 gamma0 k) • v f L mu x0 gamma0 k +
          gamma f L mu x0 gamma0 (k + 1) • x f L mu x0 gamma0 k) := by
  rfl

/-- The next iterate is the exact gradient step of size `1 / L` from the interpolation point. -/
@[simp] theorem x_succ
    (k : ℕ) :
    x f L mu x0 gamma0 (k + 1) =
      y f L mu x0 gamma0 k - (1 / L) • ∇ f (y f L mu x0 gamma0 k) := by
  rfl

/-- The next estimating-sequence center combines the current center, interpolation point,
and gradient, scaled by the reciprocal of the next curvature. -/
theorem v_succ
    (k : ℕ) :
    v f L mu x0 gamma0 (k + 1) =
      (1 / gamma f L mu x0 gamma0 (k + 1)) •
        (((1 - alpha f L mu x0 gamma0 k) * gamma f L mu x0 gamma0 k) • v f L mu x0 gamma0 k +
          (alpha f L mu x0 gamma0 k * mu) • y f L mu x0 gamma0 k -
          alpha f L mu x0 gamma0 k • ∇ f (y f L mu x0 gamma0 k)) := by
  rfl

end Trajectory

/-- The curvature sequence stays positive once `γ₀ > 0` and `L > 0`. -/
theorem gamma_pos
    (f : E → ℝ) (L mu : ℝ) (x0 : E) {gamma0 : ℝ}
    (hL : 0 < L) (hgamma0 : 0 < gamma0) :
    ∀ k : ℕ, 0 < gamma f L mu x0 gamma0 k
  | 0 => by
      rw [gamma_zero]
      exact hgamma0
  | k + 1 => by
      have hk := gamma_pos f L mu x0 hL hgamma0 k
      have hAlpha := constantStepSchemeIAlphaNext_pos (mu := mu) hL hk
      change 0 < L * constantStepSchemeIAlphaNext L mu (gamma f L mu x0 gamma0 k) ^ 2
      positivity

/-- Every coefficient `α_k` is positive once `γ₀ > 0` and `L > 0`. -/
theorem alpha_pos
    (f : E → ℝ) (L mu : ℝ) (x0 : E) {gamma0 : ℝ}
    (hL : 0 < L) (hgamma0 : 0 < gamma0) (k : ℕ) :
    0 < alpha f L mu x0 gamma0 k := by
  simpa only [alpha_eq] using
    constantStepSchemeIAlphaNext_pos hL
      (gamma_pos f L mu x0 hL hgamma0 k)

/-- Every coefficient `α_k` lies below `1` when `L > 0`, `μ < L`, and `γ₀ > 0`. -/
theorem alpha_lt_one
    (f : E → ℝ) (L mu : ℝ) (x0 : E) {gamma0 : ℝ}
    (hL : 0 < L) (hmu : mu < L) (hgamma0 : 0 < gamma0) (k : ℕ) :
    alpha f L mu x0 gamma0 k < 1 := by
  simpa only [alpha_eq] using
    alphaNext_lt_one hL hmu
      (gamma_pos f L mu x0 hL hgamma0 k)

/-- Every coefficient `α_k` belongs to `(0, 1)` when `L > 0`, `μ < L`, and `γ₀ > 0`. -/
theorem alpha_mem_Ioo
    (f : E → ℝ) (L mu : ℝ) (x0 : E) {gamma0 : ℝ}
    (hL : 0 < L) (hmu : mu < L) (hgamma0 : 0 < gamma0) (k : ℕ) :
    alpha f L mu x0 gamma0 k ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨alpha_pos f L mu x0 hL hgamma0 k,
    alpha_lt_one f L mu x0 hL hmu hgamma0 k⟩

/-- For `L > 0` and `γ₀ > 0`, each coefficient satisfies the optimal-method quadratic relation. -/
theorem alpha_equation
    (f : E → ℝ) (L mu : ℝ) (x0 : E) {gamma0 : ℝ}
    (hL : 0 < L) (hgamma0 : 0 < gamma0) (k : ℕ) :
    L * alpha f L mu x0 gamma0 k ^ (2 : ℕ) =
      (1 - alpha f L mu x0 gamma0 k) *
          gamma f L mu x0 gamma0 k +
        alpha f L mu x0 gamma0 k * mu := by
  simpa only [alpha_eq] using
    constantStepSchemeIAlphaNext_satisfies_equation hL
      (gamma_pos f L mu x0 hL hgamma0 k)

/-- For `L > 0` and `γ₀ > 0`, the next curvature is the affine combination
of the current curvature and `μ` with coefficient `α_k`. -/
theorem gamma_succ
    (f : E → ℝ) (L mu : ℝ) (x0 : E) {gamma0 : ℝ}
    (hL : 0 < L) (hgamma0 : 0 < gamma0) (k : ℕ) :
    gamma f L mu x0 gamma0 (k + 1) =
      (1 - alpha f L mu x0 gamma0 k) *
          gamma f L mu x0 gamma0 k +
        alpha f L mu x0 gamma0 k * mu := by
  calc
    gamma f L mu x0 gamma0 (k + 1)
        = L * alpha f L mu x0 gamma0 k ^ (2 : ℕ) := rfl
    _ =
        (1 - alpha f L mu x0 gamma0 k) *
            gamma f L mu x0 gamma0 k +
          alpha f L mu x0 gamma0 k * mu :=
      alpha_equation f L mu x0 hL hgamma0 k

/-- For `L > 0` and a differentiable objective with an `L`-Lipschitz gradient, the next
iterate decreases the objective from the interpolation point by at least the squared
gradient norm there divided by `2 * L`. -/
theorem x_succ_le
    {f : E → ℝ} {L mu : ℝ} {x0 : E} {gamma0 : ℝ}
    (hL : 0 < L)
    (hDiff : Differentiable ℝ f)
    (hGrad : LipschitzWith ⟨L, le_of_lt hL⟩ (∇ f))
    (k : ℕ) :
    f (x f L mu x0 gamma0 (k + 1)) ≤
      f (y f L mu x0 gamma0 k) -
        (1 / (2 * L)) * ‖∇ f (y f L mu x0 gamma0 k)‖ ^ (2 : ℕ) := by
  simpa only [x_succ] using
    gradient_step_value_descent_of_lipschitzGradient
      f hL hDiff hGrad (y f L mu x0 gamma0 k)

/-- For `L > 0`, `0 ≤ μ < L`, and `γ₀ > 0`, the five fixed-step sequences satisfy
the accelerated gradient recurrence laws. -/
@[expose] def toRecurrence
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ)
    (hL : 0 < L) (hmu_nonneg : 0 ≤ mu) (hmu : mu < L) (hgamma0 : 0 < gamma0) :
    AcceleratedGradientRecurrence f L mu x0 gamma0 where
  L_pos := hL
  mu_nonneg := hmu_nonneg
  gamma0_pos := hgamma0
  x := x f L mu x0 gamma0
  y := y f L mu x0 gamma0
  v := v f L mu x0 gamma0
  alpha := alpha f L mu x0 gamma0
  gamma := gamma f L mu x0 gamma0
  x_zero := x_zero f L mu x0 gamma0
  v_zero := v_zero f L mu x0 gamma0
  gamma_zero := gamma_zero f L mu x0 gamma0
  alpha_mem_Ioo := alpha_mem_Ioo f L mu x0 hL hmu hgamma0
  alpha_equation := alpha_equation f L mu x0 hL hgamma0
  gamma_succ := gamma_succ f L mu x0 hL hgamma0
  y_eq := y_eq f L mu x0 gamma0
  v_succ := v_succ f L mu x0 gamma0

end ReasLib.Optimization.FixedStepAcceleratedGradient

/-- For `L > 0`, `0 ≤ μ < L`, and `γ₀ > 0`, the fixed-step recurrence of a differentiable
objective with an `L`-Lipschitz gradient defines an accelerated gradient scheme with descent. -/
@[expose] def constantStepSchemeIToGeneralOptimalMethodScheme
    (f : E → ℝ) (L mu : ℝ) (x0 : E) (gamma0 : ℝ)
    (hL : 0 < L) (hmu_nonneg : 0 ≤ mu) (hmu : mu < L) (hgamma0 : 0 < gamma0)
    (hDiff : Differentiable ℝ f)
    (hGrad : LipschitzWith ⟨L, le_of_lt hL⟩ (∇ f)) :
    ReasLib.Optimization.AcceleratedGradientScheme f L mu x0 gamma0 where
  toOptimalMethodRecurrence :=
    ReasLib.Optimization.FixedStepAcceleratedGradient.toRecurrence
      f L mu x0 gamma0 hL hmu_nonneg hmu hgamma0
  x_succ_le := ReasLib.Optimization.FixedStepAcceleratedGradient.x_succ_le hL hDiff hGrad

end
