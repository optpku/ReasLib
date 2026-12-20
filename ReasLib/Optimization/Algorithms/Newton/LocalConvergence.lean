/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long,
  Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
public import ReasLib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.InnerProductSpace.Rayleigh
public import ReasLib.Optimization.Algorithms.Newton.Step
public import ReasLib.Optimization.Algorithms.Newton.System
public import Mathlib.Analysis.InnerProductSpace.Positive
import ReasLib.Analysis.Calculus.FDeriv.Estimates
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local quadratic error bound for Newton iteration

Suppose the Hessian is `M`-Lipschitz and dominates `μ I` at a stationary
point `xStar`, with `μ, M > 0`. The Hessian remains invertible in the
closed ball of radius `2 μ / (3 M)` about `xStar`.

For a starting point in this ball the module constructs the Newton orbit
for the stationarity equation. The orbit stays in the ball, and each
successive error is bounded by the square of the current error times
`M / (2 (μ - M ‖x - xStar‖))`.

For a supplied Newton sequence in a complete real inner-product space,
the module gives a quadratic bound with constant `K / μ` and a halving
bound when the sequence starts in the open convergence ball and genuine
second derivatives exist throughout that ball. The halving bound implies convergence,
and the infimum of the stationary Hessian's Rayleigh quotient supplies the lower
bound `μ` when that Hessian is self-adjoint and strongly positive.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 1.
-/

public section

noncomputable section

universe u

open scoped Gradient InnerProduct
open NewtonSystem (AdmissiblePoint)

namespace Newton

/-- The Newton convergence constant associated to a Hessian Lipschitz constant `K`
and an explicit lower spectral bound `μ`. -/
@[expose] def convergenceConstant (K : NNReal) (μ : ℝ) : ℝ :=
  (K : ℝ) / μ

/-- The Newton convergence constant is the real quotient of the Hessian Lipschitz constant
`K` by the lower spectral bound `μ`. -/
theorem convergenceConstant_eq (K : NNReal) (μ : ℝ) :
    convergenceConstant K μ = (K : ℝ) / μ := rfl

section Model

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The local Newton model for `J` at `fStar` consists of stationarity, a self-adjoint
strongly positive Hessian at `fStar`, a global Hessian Lipschitz bound `K`, and a
specified positive lower bound `μ` for the Hessian quadratic form at `fStar`. -/
structure HasQuadraticConvergenceModel (J : H → ℝ) (fStar : H) (K : NNReal) (μ : ℝ) : Prop where
  /-- The reference point `fStar` is stationary for `J`. -/
  gradient_eq_zero : gradient J fStar = 0
  /-- The Hessian at `fStar` is self-adjoint and strongly positive. -/
  hessian_selfAdjointStronglyPositive :
    ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar)
  /-- The Hessian is `K`-Lipschitz on the whole space. -/
  hessian_lipschitz : LipschitzWith K (hessian J)
  /-- The explicit spectral lower bound `μ` is positive. -/
  mu_pos : 0 < μ
  /-- The Hessian quadratic form at `fStar` dominates `μ` times the squared norm. -/
  inner_lowerBound (h : H) : μ * ‖h‖ ^ 2 ≤ inner ℝ (hessian J fStar h) h

/-- The local Newton model holds exactly when the stationarity, Hessian positivity,
global Lipschitz, and specified positive quadratic-form bound conditions all hold. -/
theorem hasQuadraticConvergenceModel_iff (J : H → ℝ) (fStar : H) (K : NNReal) (μ : ℝ) :
    HasQuadraticConvergenceModel J fStar K μ ↔
      gradient J fStar = 0 ∧
        ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar) ∧
        LipschitzWith K (hessian J) ∧
        0 < μ ∧
        (∀ h : H, μ * ‖h‖ ^ 2 ≤ inner ℝ (hessian J fStar h) h) := by
  constructor
  · intro h
    exact ⟨h.gradient_eq_zero, h.hessian_selfAdjointStronglyPositive, h.hessian_lipschitz,
      h.mu_pos, h.inner_lowerBound⟩
  · rintro ⟨hgrad, hHess, hLip, hμ, hLower⟩
    exact ⟨hgrad, hHess, hLip, hμ, hLower⟩

namespace HasQuadraticConvergenceModel

set_option linter.defProp false in
/-- Construct the local Newton model from stationarity at `fStar`, self-adjoint strong
positivity there, the global Hessian Lipschitz bound `K`, and the positive
quadratic-form lower bound `μ` at `fStar`. -/
def ofComponents {J : H → ℝ} {fStar : H} {K : NNReal} {μ : ℝ}
    (hgrad : gradient J fStar = 0)
    (hHess : ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (hLip : LipschitzWith K (hessian J))
    (hμ : 0 < μ)
    (hLower : ∀ h : H, μ * ‖h‖ ^ 2 ≤ inner ℝ (hessian J fStar h) h) :
    Newton.HasQuadraticConvergenceModel J fStar K μ :=
  ⟨hgrad, hHess, hLip, hμ, hLower⟩

end HasQuadraticConvergenceModel

end Model

section Radius

variable {H : Type u} [NormedAddCommGroup H]

/-- The zeroth iterate `f 0` lies at distance strictly less than
`1 / (2 * convergenceConstant K μ)` from `fStar`. -/
@[expose] def StartsInConvergenceBall (f : ℕ → H) (fStar : H) (K : NNReal) (μ : ℝ) : Prop :=
  ‖f 0 - fStar‖ < 1 / (2 * convergenceConstant K μ)

/-- The starting condition is equivalent to the strict Newton radius inequality
for the displacement `f 0 - fStar`. -/
theorem startsInConvergenceBall_iff (f : ℕ → H) (fStar : H) (K : NNReal) (μ : ℝ) :
    StartsInConvergenceBall f fStar K μ ↔
      ‖f 0 - fStar‖ < 1 / (2 * convergenceConstant K μ) :=
  Iff.rfl

end Radius

section HilbertSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong positivity gives a lower bound for the norm of the Hessian image. -/
private lemma norm_hessian_lowerBound
    (J : H → ℝ) (fStar : H) {K : NNReal} {μ : ℝ}
    (hModel : HasQuadraticConvergenceModel J fStar K μ) (z : H) :
    μ * ‖z‖ ≤ ‖hessian J fStar z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn := norm_pos_iff.mpr hz
    have hi := (hModel.inner_lowerBound z).trans (real_inner_le_norm _ _)
    have hi' : (μ * ‖z‖) * ‖z‖ ≤ ‖hessian J fStar z‖ * ‖z‖ := by
      nlinarith [hi]
    exact (mul_le_mul_iff_left₀ hn).1 hi'

/-- The Newton equation and the Lipschitz remainder give the one-step quadratic bound. -/
private lemma newton_step_error
    (J : H → ℝ) (fStar : H) {K : NNReal} {μ r : ℝ}
    (hD : ∀ y ∈ Metric.ball fStar r, HasFDerivAt (gradient J) (hessian J y) y)
    (hModel : HasQuadraticConvergenceModel J fStar K μ)
    {x y : H} (hx : x ∈ Metric.ball fStar r)
    (hsmall : (K : ℝ) * ‖x - fStar‖ < μ / 2)
    (hstep : IsStep J x (y - x)) :
    ‖y - fStar‖ ≤ convergenceConstant K μ * ‖x - fStar‖ ^ 2 := by
  have hr : 0 < r := lt_of_le_of_lt (dist_nonneg : 0 ≤ dist x fStar) hx
  have hLip : LipschitzOnWith K (fderiv ℝ (gradient J)) (Metric.ball fStar r) := by
    intro a ha b hb
    rw [(hD a ha).fderiv, (hD b hb).fderiv]
    exact hModel.hessian_lipschitz.lipschitzOnWith ha hb
  have hrem := norm_sub_sub_fderiv_le_of_lipschitzOnWith (gradient J) K
    (Metric.ball fStar r) x fStar (fun z hz ↦ (hD z hz).differentiableAt) hLip
    ((convex_ball fStar r).segment_subset hx (Metric.mem_ball_self hr))
  rw [(hD x hx).fderiv] at hrem
  have hEq : hessian J x (y - fStar) =
      gradient J fStar - gradient J x - hessian J x (fStar - x) := by
    have hs := (isStep_iff J x (y - x)).1 hstep
    have hs' : hessian J x (y - x) = -gradient J x :=
      eq_neg_of_add_eq_zero_right hs
    calc
      _ = hessian J x (y - x) - hessian J x (fStar - x) := by
        rw [← map_sub]
        congr 1
        abel
      _ = _ := by rw [hs', hModel.gradient_eq_zero, zero_sub]
  have hrem' : ‖hessian J x (y - fStar)‖ ≤ (K : ℝ) / 2 * ‖x - fStar‖ ^ 2 := by
    rw [hEq, norm_sub_rev x fStar]
    exact hrem
  have hpert : ‖(hessian J fStar - hessian J x) (y - fStar)‖ ≤
      (K : ℝ) * ‖x - fStar‖ * ‖y - fStar‖ := by
    calc
      _ ≤ ‖hessian J fStar - hessian J x‖ * ‖y - fStar‖ :=
        (hessian J fStar - hessian J x).le_opNorm _
      _ ≤ ((K : ℝ) * ‖fStar - x‖) * ‖y - fStar‖ :=
        mul_le_mul_of_nonneg_right (hModel.hessian_lipschitz.norm_sub_le _ _) (norm_nonneg _)
      _ = _ := by rw [norm_sub_rev fStar x]
  have hnorm : ‖hessian J fStar (y - fStar)‖ ≤
      (K : ℝ) * ‖x - fStar‖ * ‖y - fStar‖ + (K : ℝ) / 2 * ‖x - fStar‖ ^ 2 := by
    calc
      _ = ‖(hessian J fStar - hessian J x) (y - fStar) + hessian J x (y - fStar)‖ := by
        simp only [sub_apply, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hpert hrem')
  have hlower := norm_hessian_lowerBound J fStar hModel (y - fStar)
  have hhalf : μ / 2 * ‖y - fStar‖ ≤ (K : ℝ) / 2 * ‖x - fStar‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le) (norm_nonneg (y - fStar))]
  rw [convergenceConstant_eq]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hModel.mu_pos).2
  nlinarith [hhalf]

/-- A sequence satisfying the Newton equation and starting strictly inside the convergence ball
has a quadratic error bound with constant `K / μ` and a uniform halving bound at every step,
given the local convergence model and genuine second derivatives throughout the ball.
The halving bound keeps all iterates in this ball. -/
theorem iterate_quadratic_and_half_error_bounds
    (J : H → ℝ) (f : ℕ → H) (fStar : H) {K : NNReal} {μ : ℝ}
    (hSecondDerivative : ∀ y ∈ Metric.ball fStar (1 / (2 * convergenceConstant K μ)),
      HasFDerivAt J (fderiv ℝ J y) y ∧
        HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hModel : HasQuadraticConvergenceModel J fStar K μ)
    (hNewton : IsIterateSequence J f)
    (h0 : StartsInConvergenceBall f fStar K μ) :
    (∀ v : ℕ, ‖f (v + 1) - fStar‖ ≤ convergenceConstant K μ * ‖f v - fStar‖ ^ 2) ∧
      (∀ v : ℕ, ‖f (v + 1) - fStar‖ ≤ ‖f v - fStar‖ / 2) := by
  let c := convergenceConstant K μ
  have hstart : ‖f 0 - fStar‖ < 1 / (2 * c) :=
    (startsInConvergenceBall_iff f fStar K μ).1 h0
  have hc : 0 < c := by
    have hr := lt_of_le_of_lt (norm_nonneg _) hstart
    have hpos := (one_div_pos).1 hr
    linarith
  have hD : ∀ y ∈ Metric.ball fStar (1 / (2 * c)),
      HasFDerivAt (gradient J) (hessian J y) y := by
    intro y hy
    let R := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have heq : R.comp (fderiv ℝ (fderiv ℝ J) y) = hessian J y := by
      ext h
      apply ext_inner_right ℝ
      intro k
      change inner ℝ ((InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ (fderiv ℝ J) y) h)) k = inner ℝ (hessian J y h) k
      rw [InnerProductSpace.toDual_symm_apply, hessian_inner]
    rw [← heq]
    exact R.hasFDerivAt.comp y (hSecondDerivative y hy).2
  have hsmall : ∀ {x : H}, ‖x - fStar‖ < 1 / (2 * c) → c * ‖x - fStar‖ < 1 / 2 := by
    intro x hx
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hc)).1 hx
    nlinarith
  have hstep : ∀ v, ‖f v - fStar‖ < 1 / (2 * c) →
      ‖f (v + 1) - fStar‖ ≤ c * ‖f v - fStar‖ ^ 2 := by
    intro v hv
    have hs : (K : ℝ) * ‖f v - fStar‖ < μ / 2 := by
      have hs := hsmall hv
      change (K : ℝ) / μ * ‖f v - fStar‖ < 1 / 2 at hs
      rw [div_mul_eq_mul_div] at hs
      have := (div_lt_iff₀ hModel.mu_pos).1 hs
      nlinarith
    exact newton_step_error J fStar hD hModel (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
      hs (hNewton v)
  have hhalf : ∀ v, ‖f v - fStar‖ < 1 / (2 * c) →
      ‖f (v + 1) - fStar‖ ≤ ‖f v - fStar‖ / 2 := by
    intro v hv
    have hq := hstep v hv
    have hs := hsmall hv
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (norm_nonneg (f v - fStar))]
  have hball : ∀ v, ‖f v - fStar‖ < 1 / (2 * c) := by
    intro v
    induction v with
    | zero => exact hstart
    | succ v hv =>
      have hh := hhalf v hv
      have hn := norm_nonneg (f v - fStar)
      linarith
  exact ⟨fun v ↦ hstep v (hball v), fun v ↦ hhalf v (hball v)⟩

/-- If the objective has genuine second derivatives throughout the convergence ball and
satisfies the local Newton model at `fStar` with Lipschitz constant `K` and lower bound `μ`,
a Newton sequence starting in the ball satisfies the quadratic error bound with constant
`K / μ` at every step. -/
theorem iterate_quadratic_error_bound
    (J : H → ℝ) (f : ℕ → H) (fStar : H) {K : NNReal} {μ : ℝ}
    (hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * convergenceConstant K μ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hModel : HasQuadraticConvergenceModel J fStar K μ)
    (hNewton : IsIterateSequence J f)
    (h0 : StartsInConvergenceBall f fStar K μ) :
    ∀ v : ℕ,
      ‖f (v + 1) - fStar‖ ≤
        convergenceConstant K μ * ‖f v - fStar‖ ^ 2 := by
  exact (iterate_quadratic_and_half_error_bounds J f fStar hSecondDerivative hModel hNewton h0).1

/-- Under the local Newton model at `fStar` and genuine second derivatives throughout the
convergence ball, a Newton sequence starting in that ball converges to `fStar`. -/
theorem tendsto_of_quadratic_model
    (J : H → ℝ) (f : ℕ → H) (fStar : H) {K : NNReal} {μ : ℝ}
    (hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * convergenceConstant K μ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hModel : HasQuadraticConvergenceModel J fStar K μ)
    (hNewton : IsIterateSequence J f)
    (h0 : StartsInConvergenceBall f fStar K μ) :
    Filter.Tendsto f Filter.atTop (nhds fStar) := by
  have hhalf :=
    (iterate_quadratic_and_half_error_bounds J f fStar hSecondDerivative hModel hNewton h0).2
  have hgeom : ∀ v : ℕ, ‖f v - fStar‖ ≤ (1 / 2 : ℝ) ^ v * ‖f 0 - fStar‖ := by
    intro v
    exact le_geom (u := fun k ↦ ‖f k - fStar‖) (c := (1 / 2 : ℝ)) (by norm_num) v
      (fun k _ ↦ by simpa [div_eq_mul_inv, mul_comm] using hhalf k)
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Filter.Tendsto (fun v : ℕ ↦ (1 / 2 : ℝ) ^ v * ‖f 0 - fStar‖)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖f 0 - fStar‖
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun v ↦ by simpa [dist_eq_norm] using hgeom v) ht

/-- The infimum of the Rayleigh quotient of the Hessian of `J` at `fStar` over nonzero
directions. -/
@[expose] def hessianRayleighInf (J : H → ℝ) (fStar : H) : ℝ :=
  (hessian J fStar).rayleighInf

/-- The Newton convergence constant given by the Hessian Lipschitz constant `γ` divided
by the Rayleigh infimum of the Hessian at `fStar`. -/
@[expose] def spectralConvergenceConstant (J : H → ℝ) (fStar : H) (γ : NNReal) : ℝ :=
  convergenceConstant γ (hessianRayleighInf J fStar)

/-- On a nontrivial space, the Rayleigh infimum of a self-adjoint strongly positive
Hessian is positive. -/
theorem hessianRayleighInf_pos
    [Nontrivial H]
    (J : H → ℝ) (fStar : H)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar)) :
    0 < hessianRayleighInf J fStar := by
  obtain ⟨μ, hμ, hLower⟩ := hHess.exists_inner_lowerBound
  refine hμ.trans_le (((hessian J fStar).le_rayleighInf_iff μ).2 ?_)
  intro h
  simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hLower h

/-- For a self-adjoint strongly positive Hessian at `fStar` on a nontrivial space, its
Rayleigh infimum times the squared norm of a direction bounds its quadratic form below. -/
theorem hessianRayleighInf_mul_norm_sq_le_inner
    [Nontrivial H]
    (J : H → ℝ) (fStar : H)
    (_hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (h : H) :
    hessianRayleighInf J fStar * ‖h‖ ^ 2 ≤ inner ℝ (hessian J fStar h) h := by
  simpa [hessianRayleighInf, ContinuousLinearMap.reApplyInnerSelf_apply] using
    (hessian J fStar).rayleighInf_mul_norm_sq_le_reApplyInnerSelf h

/-- Stationarity at `fStar`, a self-adjoint strongly positive Hessian there, and a global
Hessian Lipschitz bound give the local Newton model with the Hessian's Rayleigh infimum
as its positive quadratic-form lower bound. -/
theorem HasQuadraticConvergenceModel.ofStronglyPositiveHessian
    [Nontrivial H]
    (J : H → ℝ) (fStar : H) {γ : NNReal}
    (hgrad : gradient J fStar = 0)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (hLip : LipschitzWith γ (hessian J)) :
    HasQuadraticConvergenceModel J fStar γ (hessianRayleighInf J fStar) := by
  exact HasQuadraticConvergenceModel.ofComponents hgrad hHess hLip
    (hessianRayleighInf_pos J fStar hHess)
    (hessianRayleighInf_mul_norm_sq_le_inner J fStar hHess)

/-- Suppose `fStar` is stationary for `J`, its Hessian is self-adjoint and strongly
positive there, and the Hessian is globally `γ`-Lipschitz. If `J` has genuine second
derivatives throughout the open convergence ball, a Newton sequence starting strictly
within radius `1 / (2 * spectralConvergenceConstant J fStar γ)` converges to `fStar`.
At every step the error is at most the same spectral convergence constant times the
square of the preceding error. -/
theorem tendsto_and_quadratic_error_bound
    (J : H → ℝ) (f : ℕ → H) (fStar : H) {γ : NNReal}
    (hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * spectralConvergenceConstant J fStar γ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hgrad : gradient J fStar = 0)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (hLip : LipschitzWith γ (hessian J))
    (hNewton : IsIterateSequence J f)
    (h0 : ‖f 0 - fStar‖ < 1 / (2 * spectralConvergenceConstant J fStar γ)) :
    Filter.Tendsto f Filter.atTop (nhds fStar) ∧
      ∀ v : ℕ,
        ‖f (v + 1) - fStar‖ ≤ spectralConvergenceConstant J fStar γ * ‖f v - fStar‖ ^ 2 := by
  obtain hH | hH := subsingleton_or_nontrivial H
  · have hEmpty :
        (Set.range fun x : {h : H // h ≠ 0} ↦ (hessian J fStar).rayleighQuotient x) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, rfl⟩
      exact x.property (@Subsingleton.elim H hH x.val 0)
    have hInf : hessianRayleighInf J fStar = 0 := by
      change sInf (Set.range fun x : {h : H // h ≠ 0} ↦ (hessian J fStar).rayleighQuotient x) = 0
      rw [hEmpty, Real.sInf_empty]
    have hFalse : ‖f 0 - fStar‖ < 0 := by
      simpa [spectralConvergenceConstant, convergenceConstant_eq, hInf] using h0
    exact (not_lt_of_ge (norm_nonneg _) hFalse).elim
  · have hModel :=
      @HasQuadraticConvergenceModel.ofStronglyPositiveHessian H _ _ _ hH
        J fStar γ hgrad hHess hLip
    have hStart : StartsInConvergenceBall f fStar γ (hessianRayleighInf J fStar) :=
      (startsInConvergenceBall_iff f fStar γ (hessianRayleighInf J fStar)).2 h0
    exact ⟨tendsto_of_quadratic_model J f fStar hSecondDerivative hModel hNewton hStart,
      iterate_quadratic_error_bound J f fStar hSecondDerivative hModel hNewton hStart⟩

/-- Suppose `J` has first and second Fréchet derivatives throughout the open ball
about `fStar` of radius `1 / (2 * spectralConvergenceConstant J fStar γ)`.
If `fStar` is stationary, its Hessian is self-adjoint and strongly positive,
and the Hessian is globally `γ`-Lipschitz, a Newton sequence starting strictly
inside the ball satisfies the quadratic error bound at every step. The coefficient
is `γ` divided by the Rayleigh infimum of the Hessian at `fStar`. -/
theorem iterate_quadratic_error_bound_of_stronglyPositiveHessian
    (J : H → ℝ) (f : ℕ → H) (fStar : H) {γ : NNReal}
    (hSecondDerivative :
      ∀ y ∈ Metric.ball fStar (1 / (2 * spectralConvergenceConstant J fStar γ)),
        HasFDerivAt J (fderiv ℝ J y) y ∧
          HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) y) y)
    (hgrad : gradient J fStar = 0)
    (hHess :
      ContinuousLinearMap.SelfAdjointStronglyPositive (hessian J fStar))
    (hLip : LipschitzWith γ (hessian J))
    (hNewton : IsIterateSequence J f)
    (h0 : ‖f 0 - fStar‖ < 1 / (2 * spectralConvergenceConstant J fStar γ)) :
    ∀ v : ℕ,
      ‖f (v + 1) - fStar‖ ≤ spectralConvergenceConstant J fStar γ * ‖f v - fStar‖ ^ 2 :=
  (tendsto_and_quadratic_error_bound J f fStar hSecondDerivative hgrad hHess hLip hNewton h0).2

end HilbertSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The local convergence radius `2 μ / (3 M)` for Newton iteration, with positivity of `M`
encoded in `M : NNRealˣ`. -/
@[expose] def localRadius (μ : ℝ) (M : NNRealˣ) : ℝ :=
  2 * μ / (3 * (M : ℝ))

/-- Expanding `localRadius μ M` gives the formula `2 μ / (3 M)`. -/
theorem localRadius_def (μ : ℝ) (M : NNRealˣ) :
    localRadius μ M = 2 * μ / (3 * (M : ℝ)) :=
  rfl

section

variable {μ : ℝ} {M : NNRealˣ} {f : E → ℝ} {xStar x0 : E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Inside the local Newton ball, the scaled error term is bounded by
`2 μ / 3`. -/
private theorem local_scaled_error_le
    {x : E} (hx : ‖x - xStar‖ ≤ localRadius μ M) :
    (M : ℝ) * ‖x - xStar‖ ≤ 2 * μ / 3 := by
  have hM_pos : 0 < (M : ℝ) := by
    have hnonneg : 0 ≤ (M : ℝ) := by
      positivity
    have hne : (M : ℝ) ≠ 0 := by
      exact_mod_cast M.ne_zero
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hscaled := mul_le_mul_of_nonneg_left hx hM_pos.le
  dsimp [localRadius] at hscaled
  have hthreeM_ne : (3 : ℝ) * (M : ℝ) ≠ 0 := by
    positivity
  field_simp [hthreeM_ne] at hscaled
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The spectral margin `μ - M ‖x - x*‖` stays above `μ / 3` inside
`B(x*, 2 μ / (3 M))`. -/
private theorem local_margin_lower
    {x : E} (hx : ‖x - xStar‖ ≤ localRadius μ M) :
    μ / 3 ≤ μ - (M : ℝ) * ‖x - xStar‖ := by
  -- Convert the ball constraint into the textbook `M ‖x - x*‖ ≤ 2 μ / 3` bound.
  have hscaled := local_scaled_error_le (μ := μ) (M := M) (xStar := xStar) hx
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The spectral margin in the denominator of the Newton estimate is
strictly positive on the local Newton ball. -/
private theorem local_margin_pos
    (hμ : 0 < μ) {x : E} (hx : ‖x - xStar‖ ≤ localRadius μ M) :
    0 < μ - (M : ℝ) * ‖x - xStar‖ := by
  -- The explicit lower bound `μ / 3` gives the positivity needed for invertibility estimates.
  have hmargin : μ / 3 ≤ μ - (M : ℝ) * ‖x - xStar‖ :=
    local_margin_lower (μ := μ) (M := M) (xStar := xStar) hx
  have hthird_pos : 0 < μ / 3 := by
    positivity
  exact lt_of_lt_of_le hthird_pos hmargin

/-- The Hessian at any point `x` inherits the lower Loewner bound `μ - M ‖x - x*‖`. -/
private theorem hessian_shift_isPositive
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    {x : E} :
    (hessian f x - (μ - (M : ℝ) * ‖x - xStar‖) • (1 : E →L[ℝ] E)).IsPositive := by
  let s : ℝ := (M : ℝ) * ‖x - xStar‖
  have hHstar' : (hessian f xStar - μ • (1 : E →L[ℝ] E)).IsPositive := by
    simpa [hessian_def] using hHstar
  have hloewner : hessian f xStar - s • (1 : E →L[ℝ] E) ≤ hessian f x := by
    -- The Hessian-Lipschitz comparison transports the lower bound from `xStar` to `x`.
    simpa [s] using
      (HasLipschitzContinuousHessian.loewner_bounds (M := (M : NNReal)) hf xStar x).1
  rw [ContinuousLinearMap.le_def] at hloewner
  have hsum :
      (hessian f x - (μ - s) • (1 : E →L[ℝ] E)) =
        (hessian f x - (hessian f xStar - s • (1 : E →L[ℝ] E))) +
          (hessian f xStar - μ • (1 : E →L[ℝ] E)) := by
    ext u
    rw [sub_smul]
    abel_nf
  -- Split the shifted Hessian into the transported comparison term and the base-point positivity.
  rw [hsum]
  exact hloewner.add hHstar'

/-- If the Hessian is `M`-Lipschitz and dominates `μ I` at the center for `μ > 0`,
then it is nonsingular throughout the closed ball of radius `2 μ / (3 M)`. -/
theorem hessian_det_ne_zero_of_mem_localBall
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    {x : E} (hx : ‖x - xStar‖ ≤ localRadius μ M) :
    (fderiv ℝ (∇ f) x).det ≠ 0 := by
  let c : ℝ := μ - (M : ℝ) * ‖x - xStar‖
  have hc_pos : 0 < c :=
    local_margin_pos (μ := μ) (M := M) (xStar := xStar) hμ hx
  have hshift_pos :
      (hessian f x - c • (1 : E →L[ℝ] E)).IsPositive := by
    simpa [c] using
      hessian_shift_isPositive
        (μ := μ) (M := M) (f := f) (xStar := xStar) hf hHstar
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hker
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hu_zero : hessian f x u = 0 := by
    rw [hessian_def]
    exact hu_mem
  have hquad_nonneg : c * ‖u‖ ^ (2 : ℕ) ≤ 0 := by
    -- A nonzero kernel vector would force the positive quadratic form to become strictly negative.
    simpa [c, hu_zero, inner_smul_left, inner_self_eq_norm_sq_to_K] using
      hshift_pos.inner_nonneg_left u
  have hnorm_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
    positivity
  have hprod_pos : 0 < c * ‖u‖ ^ (2 : ℕ) := by
    positivity
  linarith

/-- A point of the closed local Newton ball, bundled with the nonsingularity of its Hessian
for the Newton system `∇ f = 0`. -/
abbrev localPoint
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    {x : E} (hx : ‖x - xStar‖ ≤ localRadius μ M) :
    AdmissiblePoint (∇ f) :=
  ⟨x, hessian_det_ne_zero_of_mem_localBall hμ hf hHstar hx⟩

/-- The inverse Hessian on the local Newton ball is controlled by the
reciprocal spectral margin `1 / (μ - M ‖x - x*‖)`. -/
private theorem inverse_hessian_apply_le_of_mem_localBall
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    {x : E} (hx : ‖x - xStar‖ ≤ localRadius μ M) :
    let A := fderiv ℝ (∇ f) x
    let Ainv :=
      ((A.toContinuousLinearEquivOfDetNeZero
        (hessian_det_ne_zero_of_mem_localBall hμ hf hHstar hx)).symm :
          E →L[ℝ] E)
    ∀ v : E, ‖Ainv v‖ ≤ (1 / (μ - (M : ℝ) * ‖x - xStar‖)) * ‖v‖ := by
  let c : ℝ := μ - (M : ℝ) * ‖x - xStar‖
  let A : E →L[ℝ] E := fderiv ℝ (∇ f) x
  let hA : A.det ≠ 0 := by
    simpa [A, hessian_def] using
      hessian_det_ne_zero_of_mem_localBall
        (μ := μ) (M := M) (f := f) (xStar := xStar) hμ hf hHstar hx
  let Ainv : E →L[ℝ] E := ((A.toContinuousLinearEquivOfDetNeZero hA).symm : E →L[ℝ] E)
  have hc_pos : 0 < c :=
    local_margin_pos (μ := μ) (M := M) (xStar := xStar) hμ hx
  have hshift_pos : (A - c • (1 : E →L[ℝ] E)).IsPositive := by
    simpa [A, c, hessian_def] using
      hessian_shift_isPositive
        (μ := μ) (M := M) (f := f) (xStar := xStar) hf hHstar
  have hlower (u : E) : c * ‖u‖ ≤ ‖A u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · have hquad_nonneg : 0 ≤ inner ℝ ((A - c • (1 : E →L[ℝ] E)) u) u :=
        hshift_pos.inner_nonneg_left u
      have hquad_le : c * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (A u) u := by
        have hrewrite :
            inner ℝ ((A - c • (1 : E →L[ℝ] E)) u) u =
              inner ℝ (A u) u - c * ‖u‖ ^ (2 : ℕ) := by
          simp [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
        rw [hrewrite] at hquad_nonneg
        linarith
      have hcs : c * ‖u‖ ^ (2 : ℕ) ≤ ‖A u‖ * ‖u‖ := by
        have hinner_le : inner ℝ (A u) u ≤ ‖A u‖ * ‖u‖ := by
          exact le_trans (le_abs_self _) <| by
            simpa [real_inner_comm] using abs_real_inner_le_norm (A u) u
        calc
          c * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (A u) u := hquad_le
          _ ≤ ‖A u‖ * ‖u‖ := hinner_le
      have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hcs' : c * ‖u‖ * ‖u‖ ≤ ‖A u‖ * ‖u‖ := by
        simpa [pow_two, mul_assoc] using hcs
      exact (mul_le_mul_iff_of_pos_right hu_norm_pos).mp hcs'
  dsimp
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · have hmain := hlower (Ainv v)
    have happly : A (Ainv v) = v := by
      exact ContinuousLinearEquiv.apply_symm_apply (A.toContinuousLinearEquivOfDetNeZero hA) v
    rw [happly] at hmain
    have hdiv : ‖Ainv v‖ ≤ ‖v‖ / c := by
      refine (le_div_iff₀ hc_pos).2 ?_
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
    change ‖Ainv v‖ ≤ (1 / c) * ‖v‖
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact hdiv

/-- A single Newton step from a point in the local Newton ball stays in that ball and satisfies
the quadratic error bound with denominator `2 (μ - M ‖x - xStar‖)`. -/
theorem localStep_mem_ball_and_quadratic_error_bound
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    {x : E}
    (hx : ‖x - xStar‖ ≤ localRadius μ M) :
    ‖NewtonSystem.step (∇ f) (localPoint hμ hf hHstar hx) - xStar‖ ≤
        localRadius μ M ∧
      ‖NewtonSystem.step (∇ f) (localPoint hμ hf hHstar hx) - xStar‖ ≤
        ((M : ℝ) * ‖x - xStar‖ ^ (2 : ℕ)) /
          (2 * (μ - (M : ℝ) * ‖x - xStar‖)) := by
  let e : E := x - xStar
  let A : E →L[ℝ] E := fderiv ℝ (∇ f) x
  let hA : A.det ≠ 0 := by
    simpa [A, hessian_def] using
      hessian_det_ne_zero_of_mem_localBall
        (μ := μ) (M := M) (f := f) (xStar := xStar) hμ hf hHstar hx
  let Ainv : E →L[ℝ] E := ((A.toContinuousLinearEquivOfDetNeZero hA).symm : E →L[ℝ] E)
  let stepPoint : AdmissiblePoint (∇ f) := localPoint hμ hf hHstar hx
  have hstep_eq :
      NewtonSystem.step (∇ f) stepPoint - xStar = Ainv (A e - ∇ f x) := by
    -- Rewrite the Newton correction as inverse Hessian applied to the gradient Taylor remainder.
    calc
      NewtonSystem.step (∇ f) stepPoint - xStar
          = (x - Ainv (∇ f x)) - xStar := by
              simp [NewtonSystem.step_def, stepPoint, A, Ainv]
      _ = e - Ainv (∇ f x) := by
            simp [e, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ = Ainv (A e) - Ainv (∇ f x) := by
            rw [show Ainv (A e) = e by
              exact ContinuousLinearEquiv.symm_apply_apply
                (A.toContinuousLinearEquivOfDetNeZero hA) e]
      _ = Ainv (A e - ∇ f x) := by
            simp
  have hremainder_raw : ‖A e - ∇ f x‖ ≤ ((M : ℝ) / 2) * ‖xStar - x‖ ^ (2 : ℕ) := by
    -- Evaluate the gradient remainder from the current point to the stationary point.
    simpa [A, e, hessian_def, hgrad, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (HasLipschitzContinuousHessian.gradient_remainder_le (M := (M : NNReal)) hf x xStar)
  have hremainder : ‖A e - ∇ f x‖ ≤ ((M : ℝ) / 2) * ‖e‖ ^ (2 : ℕ) := by
    calc
      ‖A e - ∇ f x‖ ≤ ((M : ℝ) / 2) * ‖xStar - x‖ ^ (2 : ℕ) := hremainder_raw
      _ = ((M : ℝ) / 2) * ‖e‖ ^ (2 : ℕ) := by
            rw [norm_sub_rev]
  have hAinv : ∀ v : E, ‖Ainv v‖ ≤ (1 / (μ - (M : ℝ) * ‖x - xStar‖)) * ‖v‖ := by
    simpa [A, Ainv] using
      inverse_hessian_apply_le_of_mem_localBall
        (μ := μ) (M := M) (f := f) (xStar := xStar) hμ hf hHstar hx
  have hmargin_pos : 0 < μ - (M : ℝ) * ‖x - xStar‖ :=
    local_margin_pos (μ := μ) (M := M) (xStar := xStar) hμ hx
  have hquad :
      ‖NewtonSystem.step (∇ f) stepPoint - xStar‖ ≤
        ((M : ℝ) * ‖x - xStar‖ ^ (2 : ℕ)) /
          (2 * (μ - (M : ℝ) * ‖x - xStar‖)) := by
    rw [hstep_eq]
    calc
      ‖Ainv (A e - ∇ f x)‖
          ≤ (1 / (μ - (M : ℝ) * ‖x - xStar‖)) * ‖A e - ∇ f x‖ :=
            hAinv _
      _ ≤ (1 / (μ - (M : ℝ) * ‖x - xStar‖)) * (((M : ℝ) / 2) * ‖e‖ ^ (2 : ℕ)) := by
            gcongr
      _ = ((M : ℝ) * ‖x - xStar‖ ^ (2 : ℕ)) /
            (2 * (μ - (M : ℝ) * ‖x - xStar‖)) := by
            field_simp [hmargin_pos.ne']
            ring
  have hradius_sq :
      (M : ℝ) * ‖x - xStar‖ ^ (2 : ℕ) ≤
        (M : ℝ) * (localRadius μ M) ^ (2 : ℕ) := by
    gcongr
  have hmargin_lower : μ / 3 ≤ μ - (M : ℝ) * ‖x - xStar‖ :=
    local_margin_lower (μ := μ) (M := M) (xStar := xStar) hx
  have hball : ‖NewtonSystem.step (∇ f) stepPoint - xStar‖ ≤ localRadius μ M := by
    calc
      ‖NewtonSystem.step (∇ f) stepPoint - xStar‖
          ≤ ((M : ℝ) * ‖x - xStar‖ ^ (2 : ℕ)) /
              (2 * (μ - (M : ℝ) * ‖x - xStar‖)) := hquad
      _ ≤ ((M : ℝ) * (localRadius μ M) ^ (2 : ℕ)) /
            (2 * (μ / 3)) := by
            have hden_comp : 2 * (μ / 3) ≤ 2 * (μ - (M : ℝ) * ‖x - xStar‖) := by
              gcongr
            refine (div_le_div_iff₀ ?_ ?_).2 ?_
            · positivity
            · positivity
            calc
              ((M : ℝ) * ‖x - xStar‖ ^ (2 : ℕ)) * (2 * (μ / 3))
                  ≤ ((M : ℝ) * (localRadius μ M) ^ (2 : ℕ)) * (2 * (μ / 3)) := by
                    gcongr
              _ ≤ ((M : ℝ) * (localRadius μ M) ^ (2 : ℕ)) *
                    (2 * (μ - (M : ℝ) * ‖x - xStar‖)) := by
                      gcongr
      _ = localRadius μ M := by
            have hM_pos : (0 : ℝ) < (M : ℝ) := by
              have hnonneg : 0 ≤ (M : ℝ) := by
                positivity
              have hne : (M : ℝ) ≠ 0 := by
                exact_mod_cast M.ne_zero
              exact lt_of_le_of_ne hnonneg (Ne.symm hne)
            rw [localRadius_def]
            field_simp [hM_pos.ne']
  exact ⟨hball, hquad⟩

private abbrev LocalState (μ : ℝ) (M : NNRealˣ) (xStar : E) :=
  {x : E // ‖x - xStar‖ ≤ localRadius μ M}

private def localStateStep
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive) :
    LocalState μ M xStar → LocalState μ M xStar :=
  fun x ↦
    let hstep :=
      localStep_mem_ball_and_quadratic_error_bound
        hμ hf hgrad hHstar x.property
    ⟨NewtonSystem.step (∇ f) (localPoint hμ hf hHstar x.property), hstep.1⟩

private def localStateOrbit
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) :
    ℕ → LocalState μ M xStar :=
  fun k ↦
    ((localStateStep hμ hf hgrad hHstar)^[k]
      ⟨x0, hx0⟩)

/-- The recursive state orbit advances by one application of the local
Newton state step. -/
private theorem localStateOrbit_succ
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) (k : ℕ) :
    localStateOrbit hμ hf hgrad hHstar hx0 (k + 1) =
      localStateStep hμ hf hgrad hHstar
        (localStateOrbit hμ hf hgrad hHstar hx0 k) := by
  -- This is just the canonical `Function.iterate` successor rule.
  exact Function.iterate_succ_apply' _ k _

/-- The local Newton method starts from the prescribed
initial point `x0`. -/
private theorem localMethod_x_zero
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) :
    ((localPoint hμ hf hHstar
      (localStateOrbit hμ hf hgrad hHstar hx0 0).property :
        AdmissiblePoint (∇ f)) : E) = x0 := by
  rfl

/-- The local Newton method satisfies the Newton update
at each successor step. -/
private theorem localMethod_step_eq
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) (k : ℕ) :
    ((localPoint hμ hf hHstar
      (localStateOrbit hμ hf hgrad hHstar hx0 (k + 1)).property :
        AdmissiblePoint (∇ f)) : E) =
      NewtonSystem.step (∇ f)
        (localPoint hμ hf hHstar
          (localStateOrbit hμ hf hgrad hHstar hx0 k).property) := by
  -- Expand one state-orbit step and read off the first coordinate of the resulting subtype.
  rw [localStateOrbit_succ hμ hf hgrad hHstar hx0 k]
  rfl

/-- The Newton method for `∇ f = 0` obtained by iterating the Newton step on the invariant
closed ball about the stationary point `xStar`, starting at `x0`. -/
def localMethod
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) :
    NewtonSystem.Method (∇ f) x0 :=
  NewtonSystem.Method.ofPoints
    (fun k ↦ localPoint hμ hf hHstar
      (localStateOrbit hμ hf hgrad hHstar hx0 k).property)
    (localMethod_x_zero hμ hf hgrad hHstar hx0)
    (localMethod_step_eq hμ hf hgrad hHstar hx0)

/-- The ambient trajectory of the local Newton method started at `x0`. -/
abbrev localOrbit
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) :
    ℕ → E :=
  (localMethod hμ hf hgrad hHstar hx0).iterates

/-- Every local Newton iterate stays in the closed ball of radius `2 μ / (3 M)` about `xStar`. -/
theorem localOrbit_mem_ball
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) (k : ℕ) :
    ‖localOrbit hμ hf hgrad hHstar hx0 k - xStar‖ ≤
      localRadius μ M := by
  simpa [localOrbit, localMethod] using
    (localStateOrbit hμ hf hgrad hHstar hx0 k).property

/-- The local Newton orbit starts at the prescribed initial point. -/
theorem localOrbit_zero
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) :
    localOrbit hμ hf hgrad hHstar hx0 0 = x0 :=
  (localMethod hμ hf hgrad hHstar hx0).zero_eq

/-- Each successor of the local Newton orbit is the Newton step at the current admissible point. -/
theorem localOrbit_succ
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) (k : ℕ) :
    localOrbit hμ hf hgrad hHstar hx0 (k + 1) =
      NewtonSystem.step (∇ f) ((localMethod hμ hf hgrad hHstar hx0).x k) :=
  (localMethod hμ hf hgrad hHstar hx0).succ_eq k

/-- If `f : E → ℝ` has `M`-Lipschitz Hessian for a positive constant encoded by
`M : NNRealˣ`, `xStar` is critical, and the Hessian at `xStar` dominates `μ I`, then the
recursively defined Newton orbit for the stationarity system `∇ f = 0` started at an initial
point in the closed ball of radius `2 μ / (3 M)` around `xStar` is well defined, stays in that
closed ball, and satisfies the standard quadratic one-step error estimate. -/
-- Proof sketch: first show that every point in the local ball has nondegenerate Hessian. This
-- makes the Newton step well defined there, and the one-step estimate keeps the orbit inside the
-- same ball. Iterating that invariant yields the recursive orbit together with iteratewise
-- Hessian nondegeneracy and the quadratic error bound.
theorem localOrbit_mem_ball_and_quadratic_error_bound
    (hμ : 0 < μ)
    (hf : f ∈ Set.ofPred (HasLipschitzContinuousHessian (M : NNReal)))
    (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ localRadius μ M) :
    let traj :=
      localOrbit hμ hf hgrad hHstar hx0
    (∀ k, ‖traj k - xStar‖ ≤ localRadius μ M) ∧
      (∀ k, (fderiv ℝ (∇ f) (traj k)).det ≠ 0) ∧
      ∀ k,
        ‖traj (k + 1) - xStar‖ ≤
          ((M : ℝ) * ‖traj k - xStar‖ ^ (2 : ℕ)) /
            (2 * (μ - (M : ℝ) * ‖traj k - xStar‖)) := by
  let traj := localOrbit hμ hf hgrad hHstar hx0
  refine ⟨?_, ?_, ?_⟩
  · intro k
    -- The recursive state orbit already stores the closed-ball invariant at every iterate.
    simpa [traj] using localOrbit_mem_ball hμ hf hgrad hHstar hx0 k
  · intro k
    exact (localMethod hμ hf hgrad hHstar hx0).jacobian_nondegenerate k
  · intro k
    have hstep :=
      localStep_mem_ball_and_quadratic_error_bound
        (μ := μ) (M := M) (f := f) (xStar := xStar) hμ hf hgrad hHstar
        ((localStateOrbit hμ hf hgrad hHstar hx0 k).property)
    have hsucc :
        traj (k + 1) =
          NewtonSystem.step (∇ f)
            (localPoint hμ hf hHstar
              (localStateOrbit hμ hf hgrad hHstar hx0 k).property) := by
      simpa [traj, localMethod] using
        localOrbit_succ hμ hf hgrad hHstar hx0 k
    have hsucc' :
        NewtonSystem.step (∇ f)
            (localPoint hμ hf hHstar
              (localStateOrbit hμ hf hgrad hHstar hx0 k).property) =
          traj (k + 1) := by
      simpa using hsucc.symm
    -- Specialize the one-step estimate at the `k`th orbit point and rewrite the successor iterate.
    simpa [traj, localOrbit, localMethod, hsucc'] using hstep.2

end

end Newton

end
