/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
public import ReasLib.Analysis.Convex.SelfConcordance
public import ReasLib.Optimization.NewtonDecrement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ReasLib.Analysis.Convex.FirstOrder.Gradient
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Self-concordance of the negative logarithm

On the positive real ray, the negative logarithm has Hessian local
norm `|u| / x` in direction `u` and is a self-concordant barrier with
parameter one. The affine perturbation `ε * x - log x` retains standard
self-concordance and has Newton decrement `|1 - ε * x|`. It is unbounded
below at `ε = 0` and attains its minimum at `1 / ε` when `ε > 0`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 5.
-/

public section

noncomputable section

/-- The derivative at `t` of the negative logarithm along `t ↦ x + t * u` is
`-u * (u * t + x)⁻¹`, with the totalized real derivative and inverse. -/
private theorem negLog_directionalSlice_deriv (x u t : ℝ) :
    deriv (directionalSlice (fun y : ℝ ↦ -Real.log y) x u) t = -u * (u * t + x)⁻¹ := by
  -- Differentiate the shifted-and-scaled logarithm, then carry the outer minus sign.
  change deriv (-fun s : ℝ ↦ Real.log (x + s * u)) t = -u * (u * t + x)⁻¹
  calc
    deriv (-fun s : ℝ ↦ Real.log (x + s * u)) t
        = -deriv (fun s : ℝ ↦ Real.log (x + s * u)) t := by
            exact deriv.neg
    _ = -deriv (fun s : ℝ ↦ Real.log (u * s + x)) t := by
          exact congrArg (fun h : ℝ → ℝ ↦ -deriv h t) (by
            funext s
            rw [mul_comm s u, add_comm x])
    _ = -(u * deriv (fun s : ℝ ↦ Real.log (s + x)) (u * t)) := by
          congr 1
          simpa [Function.comp] using
            deriv_comp_mul_left u (fun s : ℝ ↦ Real.log (s + x)) t
    _ = -(u * (u * t + x)⁻¹) := by rw [deriv_comp_add_const, Real.deriv_log]
    _ = -u * (u * t + x)⁻¹ := (neg_mul _ _).symm

/-- At a positive real point `x`, the Hessian quadratic form of `y ↦ -log y`
in direction `u` is `u^2 / x^2`. -/
theorem negLog_hessian_quadratic_form_eq {x u : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    inner ℝ u (hessian (fun y : ℝ ↦ -Real.log y) x u) = u ^ (2 : ℕ) / x ^ (2 : ℕ) := by
  have hx0 : 0 < x := hx
  have hcont : ContDiffAt ℝ 2 (fun y : ℝ ↦ -Real.log y) x := by
    -- Positive points lie away from the singularity of `log`, so the barrier is `C²` there.
    simpa using (Real.contDiffAt_log.2 hx0.ne').neg
  have hsecond :
      secondDirectionalDerivative (fun y : ℝ ↦ -Real.log y) x u = u ^ (2 : ℕ) / x ^ (2 : ℕ) := by
    -- Compute the second derivative of the scalar slice by differentiating the affine-inverse
    -- formula once more and evaluating at `t = 0`.
    calc
      secondDirectionalDerivative (fun y : ℝ ↦ -Real.log y) x u
          = deriv (deriv (directionalSlice (fun y : ℝ ↦ -Real.log y) x u)) 0 := by
              simp [secondDirectionalDerivative, iteratedDeriv_succ]
      _ = deriv (fun t : ℝ ↦ -u * (u * t + x)⁻¹) 0 := by
            congr 1
            ext t
            rw [negLog_directionalSlice_deriv]
      _ = (-u) * deriv (fun t : ℝ ↦ (u * t + x)⁻¹) 0 := by
            rw [deriv_const_mul_field]
      _ = (-u) * (u * deriv (fun t : ℝ ↦ (t + x)⁻¹) (u * 0)) := by
            have hmul :
                deriv (fun t : ℝ ↦ (u * t + x)⁻¹) 0 =
                  u * deriv (fun t : ℝ ↦ (t + x)⁻¹) (u * 0) := by
              simpa [Function.comp] using
                deriv_comp_mul_left u (fun t : ℝ ↦ (t + x)⁻¹) 0
            rw [hmul]
      _ = (-u) * (u * deriv Inv.inv x) := by
            rw [deriv_comp_add_const]
            simp
      _ = (-u) * (u * (-(x ^ (2 : ℕ))⁻¹)) := by rw [deriv_inv]
      _ = u ^ (2 : ℕ) / x ^ (2 : ℕ) := by
            field_simp [hx0.ne']
  -- Identify the second directional derivative with the Hessian quadratic form.
  calc
    inner ℝ u (hessian (fun y : ℝ ↦ -Real.log y) x u)
        = secondDirectionalDerivative (fun y : ℝ ↦ -Real.log y) x u := by
            symm
            exact secondDirectionalDerivative_eq_hessian_quadratic_form hcont
    _ = u ^ (2 : ℕ) / x ^ (2 : ℕ) := hsecond

/-- At a positive real point `x`, the Hessian local norm of direction `u` for
`y ↦ -log y` is `|u| / x`. -/
theorem ConvexAnalysis.negLog_hessianLocalNorm_eq_abs_div {x u : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    ConvexAnalysis.hessianLocalNorm (fun y : ℝ ↦ -Real.log y) x u = |u| / x := by
  have hx0 : 0 < x := hx
  -- Rewrite the local norm through the Hessian quadratic form and collapse `sqrt((u/x)^2)`.
  rw [ConvexAnalysis.hessianLocalNorm_def, negLog_hessian_quadratic_form_eq hx, ← div_pow,
    Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hx0]

/-- At a positive real point `x`, the third directional derivative of `y ↦ -log y`
in direction `u` is `-2 * u^3 / x^3`. -/
theorem negLog_thirdDirectionalDerivative_eq {x u : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    thirdDirectionalDerivative (fun y : ℝ ↦ -Real.log y) x u = -2 * u ^ (3 : ℕ) / x ^ (3 : ℕ) := by
  have hx0 : 0 < x := hx
  have hinv :
      iteratedDeriv 2 (fun t : ℝ ↦ (u * t + x)⁻¹) 0 = 2 * u ^ (2 : ℕ) * x ^ (-3 : ℤ) := by
    -- The affine-inverse slice is handled by mathlib's closed formula for iterated derivatives.
    rw [iteratedDeriv_eq_iterate]
    simpa [pow_two] using congrArg (fun f : ℝ → ℝ ↦ f 0) (iter_deriv_inv_linear 2 u x)
  -- Differentiate the slice once to an affine inverse, then invoke the closed inverse formula.
  calc
    thirdDirectionalDerivative (fun y : ℝ ↦ -Real.log y) x u
        = iteratedDeriv 2 (deriv (directionalSlice (fun y : ℝ ↦ -Real.log y) x u)) 0 := by
            simp [thirdDirectionalDerivative, iteratedDeriv_succ']
    _ = iteratedDeriv 2 (fun t : ℝ ↦ -u * (u * t + x)⁻¹) 0 := by
          congr 1
          ext t
          rw [negLog_directionalSlice_deriv]
    _ = -u * iteratedDeriv 2 (fun t : ℝ ↦ (u * t + x)⁻¹) 0 := by
          rw [iteratedDeriv_const_mul_field]
    _ = -u * (2 * u ^ (2 : ℕ) * x ^ (-3 : ℤ)) := by rw [hinv]
    _ = -2 * u ^ (3 : ℕ) / x ^ (3 : ℕ) := by
          rw [zpow_neg]
          field_simp [hx0.ne']

namespace ConvexAnalysis

/-- At a positive real point `x`, the absolute third directional derivative of
`y ↦ -log y` in direction `u` equals twice the cube of its Hessian local norm. -/
theorem abs_negLog_thirdDirectionalDerivative_eq {x u : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    |thirdDirectionalDerivative (fun y : ℝ ↦ -Real.log y) x u| =
      2 * hessianLocalNorm (fun y : ℝ ↦ -Real.log y) x u ^ (3 : ℕ) := by
  have hx0 : 0 < x := hx
  rw [negLog_thirdDirectionalDerivative_eq hx, negLog_hessianLocalNorm_eq_abs_div hx,
    abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hx0, div_pow, mul_div_assoc]
  norm_num

/-- The univariate logarithmic barrier `x ↦ -log x` is standard self-concordant
on the positive real ray. -/
theorem negLog_isStandardSelfConcordantOn :
    IsStandardSelfConcordantOn (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.log x) := by
  have hC3 : ContDiffOn ℝ 3 (fun x : ℝ ↦ -Real.log x) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hx
    exact (Real.contDiffAt_log.2 hx0.ne').neg.contDiffWithinAt
  refine ⟨isOpen_Ioi, hC3, strictConcaveOn_log_Ioi.concaveOn.neg, ?_⟩
  intro x hx u
  change |iteratedFDeriv ℝ 3 (fun y : ℝ ↦ -Real.log y) x (fun _ ↦ u)| ≤ _
  rw [← thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem isOpen_Ioi hC3 hx]
  simpa using (abs_negLog_thirdDirectionalDerivative_eq (u := u) hx).le

open scoped Gradient HessianLocalNorm NewtonDecrement

/-- The real negative logarithm `x ↦ -log x` is a `1`-self-concordant barrier on the
positive real ray. At each positive point `x`, its first and second derivatives are
`-1 / x` and `1 / x^2`, and the barrier inequality is attained in direction `-x`. -/
theorem negLog_isSelfConcordantBarrierOnWith :
    IsSelfConcordantBarrierOnWith (Set.Ioi (0 : ℝ)) 1 (fun x : ℝ ↦ -Real.log x) := by
  refine ⟨negLog_isStandardSelfConcordantOn, ?_⟩
  intro x hx u
  rw [negLog_hessian_quadratic_form_eq hx, gradient_eq_deriv']
  have hderiv : deriv (fun y : ℝ ↦ -Real.log y) x = -x⁻¹ := by
    change deriv (-Real.log) x = -x⁻¹
    rw [deriv.neg, Real.deriv_log]
  rw [hderiv, RCLike.inner_apply, RCLike.conj_to_real, NNReal.coe_one, ← div_pow]
  simp only [div_eq_mul_inv]
  nlinarith only [sq_nonneg (1 + u * x⁻¹)]

/-- The affine perturbation `x ↦ ε x - log x` of the logarithmic barrier on `(0, ∞)`. -/
@[expose] def affineLogBarrier (ε : ℝ) : ℝ → ℝ :=
  fun x ↦ ε * x - Real.log x

/-- Evaluating `affineLogBarrier ε` gives the formula `ε x - log x`. -/
@[simp]
theorem affineLogBarrier_apply (ε x : ℝ) :
    affineLogBarrier ε x = ε * x - Real.log x :=
  rfl

/-- On `(0, ∞)`, the affine-log barrier has derivative `ε - 1 / x`. -/
private theorem hasDerivAt_affineLogBarrier
    {ε x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (affineLogBarrier ε) (ε - 1 / x) x := by
  have hx0 : 0 < x := hx
  -- Differentiate the affine part and the logarithmic part separately.
  have haffine : HasDerivAt (fun y : ℝ ↦ ε * y) ε x := hasDerivAt_const_mul ε
  have hlog : HasDerivAt Real.log (1 / x) x := by
    simpa only [one_div] using Real.hasDerivAt_log hx0.ne'
  unfold affineLogBarrier
  exact haffine.fun_sub hlog

-- Proof sketch: differentiate the affine term `x ↦ ε x` and the logarithmic term separately on
-- `(0, ∞)`, then combine the resulting scalar formulas.
/-- The first derivative of `x ↦ ε x - log x` on `(0, ∞)` is `ε - 1 / x`. -/
theorem deriv_affineLogBarrier (ε x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    deriv (affineLogBarrier ε) x = ε - 1 / x := by
  -- Read the derivative from the pointwise `HasDerivAt` witness.
  simpa using (hasDerivAt_affineLogBarrier (ε := ε) hx).deriv

-- Proof sketch: differentiate `deriv_affineLogBarrier` once more on `(0, ∞)` and
-- simplify the rational expression.
/-- The second derivative of `x ↦ ε x - log x` on `(0, ∞)` is `1 / x^2`. -/
theorem secondDeriv_affineLogBarrier (ε x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    iteratedDeriv 2 (affineLogBarrier ε) x = 1 / x ^ 2 := by
  have hx0 : 0 < x := hx
  -- Near a positive point, the first derivative is the explicit rational function `ε - 1 / y`.
  calc
    iteratedDeriv 2 (affineLogBarrier ε) x
        = deriv (deriv (affineLogBarrier ε)) x := by
            simp [iteratedDeriv_succ]
    _ = deriv (fun y : ℝ ↦ ε - 1 / y) x := by
          apply Filter.EventuallyEq.deriv_eq
          filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
          simpa using deriv_affineLogBarrier ε y hy
    _ = 1 / x ^ 2 := by
          -- Differentiate the reciprocal explicitly and simplify the signs.
          rw [show (fun y : ℝ ↦ ε - 1 / y) = fun y : ℝ ↦ ε - y⁻¹ by
            funext y
            simp [one_div]]
          rw [deriv_const_sub]
          rw [show deriv (fun y : ℝ ↦ y⁻¹) x = -(x ^ (2 : ℕ))⁻¹ by
            simp [deriv_inv]]
          field_simp [hx0.ne']

/-- On `(0, ∞)`, the Hessian of the affine-log barrier is the scalar operator
`(1 / x^2) • 1`. -/
private theorem hessian_affineLogBarrier
    (ε x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    hessian (affineLogBarrier ε) x = (1 / x ^ 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
  have hgrad : ∇ (affineLogBarrier ε) = deriv (affineLogBarrier ε) :=
    funext fun _ ↦ gradient_eq_deriv'
  apply ContinuousLinearMap.ext
  intro u
  rw [hessian_def, hgrad, fderiv_eq_deriv_mul]
  have hsecond : deriv (deriv (affineLogBarrier ε)) x = 1 / x ^ 2 := by
    simpa [iteratedDeriv_succ] using secondDeriv_affineLogBarrier ε x hx
  simp only [hsecond, smul_apply, one_apply_eq_self, smul_eq_mul]

/-- At a positive real point `x`, the Hessian quadratic form of the affine-log barrier in
direction `u` is `u^2 / x^2`. -/
private theorem affineLogBarrier_hessianQuadraticForm_eq
    (ε x u : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    inner ℝ u (hessian (affineLogBarrier ε) x u) = u ^ (2 : ℕ) / x ^ (2 : ℕ) := by
  rw [hessian_affineLogBarrier ε x hx]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- The Hessian local norm of the affine-log barrier at a positive
point is `|u| / x`. -/
private theorem affineLogBarrier_hessianLocalNorm_eq
    (ε x u : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    ‖u‖[affineLogBarrier ε; x] = |u| / x := by
  have hx0 : 0 < x := hx
  rw [hessianLocalNorm_def, affineLogBarrier_hessianQuadraticForm_eq ε x u hx, ← div_pow,
    Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hx0]

/-- The third directional derivative of the affine-log barrier at a
positive point is `-2 * u^3 / x^3`. -/
private theorem affineLogBarrier_thirdDirectionalDerivative_eq
    (ε x u : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    thirdDirectionalDerivative (affineLogBarrier ε) x u =
      -2 * u ^ (3 : ℕ) / x ^ (3 : ℕ) := by
  have hslice :
      directionalSlice (affineLogBarrier ε) x u =
        fun t : ℝ ↦ ε * x + (ε * u) * t + directionalSlice (fun y : ℝ ↦ -Real.log y) x u t := by
    funext t
    simp [directionalSlice, affineLogBarrier, sub_eq_add_neg, smul_eq_mul]
    ring
  have hlinZero : iteratedDeriv 3 (fun t : ℝ ↦ ε * x + (ε * u) * t) 0 = 0 := by
    rw [iteratedDeriv_const_add (n := 3) (x := 0) (f := fun t : ℝ ↦ (ε * u) * t)
      (hn := by norm_num) (c := ε * x)]
    rw [iteratedDeriv_const_mul_field (n := 3) (ε * u) (fun t : ℝ ↦ t)]
    norm_num [iteratedDeriv_fun_id]
  have hx0 : 0 < x := hx
  have hneg : ContDiffAt ℝ 3 (directionalSlice (fun y : ℝ ↦ -Real.log y) x u) 0 := by
    have hbase : ContDiffAt ℝ 3 (fun y : ℝ ↦ -Real.log y) x := by
      simpa using (Real.contDiffAt_log.2 hx0.ne').neg
    have hline : ContDiffAt ℝ 3 (fun t : ℝ ↦ x + t * u) 0 := by
      fun_prop
    have hcomp :
        ContDiffAt ℝ 3 ((fun y : ℝ ↦ -Real.log y) ∘ fun t : ℝ ↦ x + t * u) 0 := by
      have hbase' : ContDiffAt ℝ 3 (fun y : ℝ ↦ -Real.log y) (x + 0 * u) := by
        simpa [zero_mul] using hbase
      simpa using hbase'.comp 0 hline
    rw [show directionalSlice (fun y : ℝ ↦ -Real.log y) x u =
        (fun y : ℝ ↦ -Real.log y) ∘ (fun t : ℝ ↦ x + t * u) by
      funext t
      simp [smul_eq_mul]]
    exact hcomp
  have hlin : ContDiffAt ℝ 3 (fun t : ℝ ↦ ε * x + (ε * u) * t) 0 := by
    fun_prop
  rw [thirdDirectionalDerivative, hslice]
  calc
    iteratedDeriv 3
        (fun t : ℝ ↦ ε * x + (ε * u) * t + directionalSlice (fun y : ℝ ↦ -Real.log y) x u t)
        0
        = iteratedDeriv 3 (fun t : ℝ ↦ ε * x + (ε * u) * t) 0 +
            iteratedDeriv 3 (directionalSlice (fun y : ℝ ↦ -Real.log y) x u) 0 := by
              exact iteratedDeriv_fun_add hlin hneg
    _ = thirdDirectionalDerivative (fun y : ℝ ↦ -Real.log y) x u := by
          simp [thirdDirectionalDerivative, hlinZero]
    _ = -2 * u ^ (3 : ℕ) / x ^ (3 : ℕ) := negLog_thirdDirectionalDerivative_eq hx

-- Proof sketch: verify the standard self-concordance conditions directly from the explicit
-- derivative, Hessian-local-norm, and third-directional-derivative formulas on `(0, ∞)`.
/-- For every real parameter `ε`, the affine perturbation
`x ↦ ε x - log x` is standard self-concordant on `(0, ∞)`. -/
theorem affineLogBarrier_isStandardSelfConcordantOn (ε : ℝ) :
    IsStandardSelfConcordantOn (Set.Ioi (0 : ℝ)) (affineLogBarrier ε) := by
  have hC3 : ContDiffOn ℝ 3 (affineLogBarrier ε) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hAffine : ContDiffAt ℝ 3 (fun y : ℝ ↦ ε * y) x := by
      fun_prop
    have hLog : ContDiffAt ℝ 3 Real.log x := Real.contDiffAt_log.2 hx0.ne'
    unfold affineLogBarrier
    exact (hAffine.sub hLog).contDiffWithinAt
  refine ⟨isOpen_Ioi, hC3, ?_, ?_⟩
  · apply (Hessian.convexOn_iff_hessian_isPositive isOpen_Ioi (convex_Ioi (0 : ℝ))
        (hC3.of_le (by norm_num))).2
    intro x hx
    rw [hessian_affineLogBarrier ε x hx]
    exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (by positivity)
  · intro x hx u
    change |iteratedFDeriv ℝ 3 (affineLogBarrier ε) x (fun _ ↦ u)| ≤ _
    rw [← thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem isOpen_Ioi hC3 hx,
      affineLogBarrier_thirdDirectionalDerivative_eq ε x u hx,
      affineLogBarrier_hessianLocalNorm_eq ε x u hx]
    have hx0 : 0 < x := hx
    have habs :
        |(-2 : ℝ) * u ^ (3 : ℕ) / x ^ (3 : ℕ)| = 2 * (|u| / x) ^ (3 : ℕ) := by
      have hx3 : 0 < x ^ (3 : ℕ) := by positivity
      calc
        |(-2 : ℝ) * u ^ (3 : ℕ) / x ^ (3 : ℕ)|
            = |(-2 : ℝ) * u ^ (3 : ℕ)| / |x ^ (3 : ℕ)| := by rw [abs_div]
        _ = 2 * (|u| ^ (3 : ℕ) / x ^ (3 : ℕ)) := by
              rw [abs_mul, abs_pow, abs_of_pos hx3, mul_div_assoc]
              norm_num
        _ = 2 * (|u| / x) ^ (3 : ℕ) := by
              congr 1
              rw [← div_pow]
    simpa [mul_assoc] using habs.le

/-- On `(0, ∞)`, the inverse Hessian of the affine-log barrier is the scalar operator
`x^2 • 1`. -/
private theorem inverse_hessian_affineLogBarrier
    (ε x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    (hessian (affineLogBarrier ε) x).inverse = (x ^ 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
  have hx0 : 0 < x := hx
  have hscale : (1 / x ^ 2 : ℝ) * x ^ 2 = 1 := by
    field_simp [hx0.ne']
  rw [hessian_affineLogBarrier ε x hx]
  apply ContinuousLinearMap.inverse_eq
  · apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      one_apply_eq_self, smul_eq_mul, ← mul_assoc, hscale, one_mul]
  · apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      one_apply_eq_self, smul_eq_mul, ← mul_assoc, mul_comm (x ^ 2) (1 / x ^ 2), hscale, one_mul]

-- Proof sketch: on `(0, ∞)`, the scalar Hessian is `1 / x^2`, so every nonzero direction `u`
-- satisfies `⟪u, hessian f x u⟫ = (1 / x^2) * u^2 > 0`.
/-- On `(0, ∞)`, the Hessian of `x ↦ ε x - log x` is positive definite. -/
instance affineLogBarrier_hasPositiveDefiniteHessianOn
    (ε : ℝ) :
    HasPositiveDefiniteHessianOn (Set.Ioi (0 : ℝ)) (affineLogBarrier ε) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    -- The Hessian is a nonnegative scalar multiple of the identity at every positive point.
    rw [hessian_affineLogBarrier ε x hx]
    exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (by positivity)
  · intro x hx u hu
    have hx0 : 0 < x := hx
    have hu_factor : 0 < u ^ (2 : ℕ) := by
      nlinarith [sq_pos_of_ne_zero hu]
    -- The scalar quadratic form is exactly `(1 / x^2) * u^2`.
    rw [affineLogBarrier_hessianQuadraticForm_eq ε x u hx]
    exact div_pos hu_factor (by positivity)

/-- On `(0, ∞)`, the canonical Newton decrement of `x ↦ ε x - log x` is `|1 - ε x|`. -/
theorem affineLogBarrier_newtonDecrement
    (ε x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    λ[affineLogBarrier ε; x | hx] = |1 - ε * x| := by
  have hx0 : 0 < x := hx
  -- Rewrite the decrement through the explicit inverse Hessian and scalar gradient formulas.
  rw [NewtonDecrement.ofPosDefMem_def]
  rw [gradient_eq_deriv']
  rw [deriv_affineLogBarrier ε x hx]
  rw [inverse_hessian_affineLogBarrier ε x hx]
  have hsquare :
      inner ℝ (ε - 1 / x) (((x ^ 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) (ε - 1 / x)) =
        (1 - ε * x) ^ (2 : ℕ) := by
    calc
      inner ℝ (ε - 1 / x) (((x ^ 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)) (ε - 1 / x))
          = inner ℝ (ε - 1 / x) (x ^ 2 * (ε - 1 / x)) := by
              simp
      _ = (x ^ 2 * (ε - 1 / x)) * (ε - 1 / x) := by
            have hinner :
                inner ℝ (ε - 1 / x) (x ^ 2 * (ε - 1 / x)) =
                  (x ^ 2 * (ε - 1 / x)) * (ε - 1 / x) := by
              rw [RCLike.inner_apply, RCLike.conj_to_real]
            rw [hinner]
      _ = (1 - ε * x) ^ (2 : ℕ) := by
            field_simp [hx0.ne']
            ring
  rw [hsquare, Real.sqrt_sq_eq_abs]

-- Proof sketch: specialize
-- `affineLogBarrier_newtonDecrement` to `ε = 0` and simplify.
/-- For `ε = 0`, the canonical Newton decrement of the logarithmic barrier is identically `1` on
`(0, ∞)`. -/
theorem affineLogBarrier_zero_newtonDecrement
    (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    λ[affineLogBarrier 0; x | hx] = 1 := by
  -- The closed form collapses to `|1|`.
  simpa using affineLogBarrier_newtonDecrement 0 x hx

-- Proof sketch: evaluate the objective along a sequence `x_k → ∞` inside `(0, ∞)`; the
-- logarithmic term grows without bound, so the barrier values on the domain image tend to `-∞`.
/-- The pure logarithmic barrier `x ↦ -log x` is unbounded below on its natural domain `(0, ∞)`. -/
theorem affineLogBarrier_zero_not_bddBelow :
    ¬ BddBelow (affineLogBarrier 0 '' Set.Ioi (0 : ℝ)) := by
  intro hbdd
  rcases hbdd with ⟨m, hm⟩
  let x : ℝ := Real.exp (1 - m)
  have hx : x ∈ Set.Ioi (0 : ℝ) := by
    change 0 < x
    dsimp [x]
    positivity
  have hm_eval : m ≤ affineLogBarrier 0 x := by
    exact hm ⟨x, hx, rfl⟩
  have hvalue : affineLogBarrier 0 x = m - 1 := by
    -- The exponential witness makes the logarithm evaluate exactly.
    dsimp [x, affineLogBarrier]
    rw [Real.log_exp]
    ring
  linarith

-- Proof sketch: the derivative vanishes exactly at `x = 1 / ε`, and the second derivative is
-- positive on `(0, ∞)`, so strict convexity identifies that stationary point as the global
-- minimizer over the domain.
/-- If `ε > 0`, then the global minimizer of `x ↦ ε x - log x` on `(0, ∞)` is `1 / ε`. -/
theorem isMinOn_affineLogBarrier_inv
    {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (affineLogBarrier ε) (Set.Ioi (0 : ℝ)) (1 / ε) := by
  have hbase : 1 / ε ∈ Set.Ioi (0 : ℝ) := by
    exact one_div_pos.mpr hε
  have hderivZero : HasDerivAt (affineLogBarrier ε) 0 (1 / ε) := by
    -- The stationary point is the unique positive zero of the derivative formula.
    simpa [one_div] using (hasDerivAt_affineLogBarrier (ε := ε) hbase)
  have hgradWithin :
      HasGradientWithinAt (affineLogBarrier ε) 0 (Set.Ioi (0 : ℝ)) (1 / ε) := by
    rw [hasGradientWithinAt_iff_hasFDerivWithinAt]
    exact hderivZero.hasGradientAt'.hasFDerivAt.hasFDerivWithinAt
  apply isMinOn_iff.mpr
  intro x hx
  have hconv := (affineLogBarrier_isStandardSelfConcordantOn ε).convexOn
  simpa using hconv.lower_tangent_plane_of_hasGradientWithinAt (1 / ε) hbase 0 hgradWithin x hx

end ConvexAnalysis
