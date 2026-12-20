/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import ReasLib.Analysis.Calculus.Gradient.Add
public import ReasLib.Analysis.Calculus.Gradient.Quadratic
public import ReasLib.Analysis.Calculus.LSmooth.Cocoercive
public import ReasLib.Analysis.Calculus.LSmooth.StrongConvex
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.StrongConvex
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration

/-!
# Fixed-step gradient descent for strongly convex objectives

For an `m`-strongly convex, globally `L`-smooth objective, a fixed step of
size `0 < a ≤ 2 / (m + L)` contracts squared distances by the factor
`1 - 2 a m L / (m + L)`. Iterating the bound proves convergence to a
stationary point when one is given. At a minimizer, smoothness also bounds
the objective gap by `L / 2` times the geometric squared-distance bound.
-/

@[expose] public section

section
noncomputable section
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {m : ℝ} {L : NNReal}

/- A strongly convex smooth gradient step contracts squared distances between two inputs. -/
theorem is_l_smooth_on.strongConvex_gradient_step_contract
    (hf : is_l_smooth_on f univ L) (hsc : StrongConvexOn univ m f)
    (hm : 0 < m) (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a)
    (hstep : a ≤ 2/(m+L)) (x y : E) :
    ‖(x-a • gradient f x)-(y-a • gradient f y)‖^2 ≤
      (1-a*(2*m*(L : ℝ)/(m+L)))*‖x-y‖^2 := by
  have hp := hf.strongConvex_gradient_pairing hsc hm hL x y
  have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*a by positivity)
  have hn : ‖(x-a • gradient f x)-(y-a • gradient f y)‖^2 =
      ‖x-y‖^2-2*a*inner ℝ (gradient f x-gradient f y) (x-y)+
        a^2*‖gradient f x-gradient f y‖^2 := by
    have he : (x-a • gradient f x)-(y-a • gradient f y) =
        (x-y)-a • (gradient f x-gradient f y) := by rw [smul_sub]; abel
    rw [he,norm_sub_sq_real,inner_smul_right,
      real_inner_comm (x-y) (gradient f x-gradient f y),norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hcoeff : a*(a-2/(m+L)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hstep)
  rw [hn]
  have he : ‖x-y‖^2-2*a*(m*(L : ℝ)/(m+L)*‖x-y‖^2+
      1/(m+L)*‖gradient f x-gradient f y‖^2)+a^2*‖gradient f x-gradient f y‖^2 =
      (1-a*(2*m*(L : ℝ)/(m+L)))*‖x-y‖^2 +
        a*(a-2/(m+L))*‖gradient f x-gradient f y‖^2 := by ring
  have htail := mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg ‖gradient f x-gradient f y‖)
  nlinarith [hmul,he,htail]

private lemma strongConvex_rate_nonneg (hm : 0 < m) (hL : 0 < L) {a : ℝ}
    (hstep : a ≤ 2/(m+L)) : 0 ≤ 1-a*(2*m*(L : ℝ)/(m+L)) := by
  have hsum : 0 < m+(L : ℝ) := add_pos hm hL
  have hc : 0 ≤ 2*m*(L : ℝ)/(m+L) := by positivity
  have hbound := mul_le_mul_of_nonneg_right hstep hc
  have hone : 2/(m+(L : ℝ))*(2*m*(L : ℝ)/(m+L)) ≤ 1 := by
    calc
      _ = (4*m*(L : ℝ))/(m+(L : ℝ))^2 := by
        field_simp
        ring
      _ ≤ 1 := (div_le_one₀ (sq_pos_of_pos hsum)).mpr (by nlinarith [sq_nonneg (m-(L : ℝ))])
  linarith

/- An explicit gradient trajectory has a geometric squared-distance bound to a stationary point. -/
theorem is_l_smooth_on.strongConvex_gradient_descent_rate
    (hf : is_l_smooth_on f univ L) (hsc : StrongConvexOn univ m f)
    (hm : 0 < m) (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a)
    (hstep : a ≤ 2/(m+L)) {x : ℕ → E}
    (hupdate : ∀ k, x (k+1)=x k-a • gradient f (x k)) {z : E}
    (hz : gradient f z=0) (k : ℕ) :
    ‖x k-z‖^2 ≤ (1-a*(2*m*(L : ℝ)/(m+L)))^k*‖x 0-z‖^2 := by
  apply le_geom (strongConvex_rate_nonneg hm hL hstep) k
  intro i _
  have h := hf.strongConvex_gradient_step_contract hsc hm hL ha hstep (x i) z
  simpa only [hz,smul_zero,sub_zero,← hupdate i] using h

open Filter Topology

/- Positive-step strongly convex GD converges in norm to its stationary point.
The geometric factor is proved to lie in `[0,1)`; neither primal convergence
nor convergence of the squared distances is an input. -/
theorem is_l_smooth_on.strongConvex_gradient_descent_tendsto
    (hf : is_l_smooth_on f univ L) (hsc : StrongConvexOn univ m f)
    (hm : 0 < m) (hL : 0 < L) {a : ℝ} (ha : 0 < a)
    (hstep : a ≤ 2/(m+L)) {x : ℕ → E}
    (hupdate : ∀ k, x (k+1)=x k-a • gradient f (x k)) {z : E}
    (hz : gradient f z=0) : Tendsto x atTop (𝓝 z) := by
  have hq0 := strongConvex_rate_nonneg hm hL hstep
  have hq1 : 1-a*(2*m*(L : ℝ)/(m+L)) < 1 := by
    have hp : 0 < a*(2*m*(L : ℝ)/(m+L)) := by positivity
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (‖x 0-z‖^2)
  have hsq : Tendsto (fun k => ‖x k-z‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _)
      (hf.strongConvex_gradient_descent_rate hsc hm hL ha.le hstep hupdate hz)
      (by simpa only [zero_mul] using hlim)
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using hsq.sqrt

/- Quantitative strongly convex GD rates to a minimizer. The contraction factor
is proved to lie in `[0,1)`. Both squared distance and objective gap are bounded;
stationarity is derived from the minimizer, and no convergence is assumed. -/
theorem is_l_smooth_on.strongConvex_gradient_descent_rates
    (hf : is_l_smooth_on f univ L) (hsc : StrongConvexOn univ m f)
    (hm : 0 < m) (hL : 0 < L) {a : ℝ} (ha : 0 < a)
    (hstep : a ≤ 2/(m+L)) {x : ℕ → E}
    (hupdate : ∀ k, x (k+1)=x k-a • gradient f (x k)) {z : E}
    (hz : IsMinOn f univ z) :
    let q := 1-a*(2*m*(L : ℝ)/(m+L))
    0 ≤ q ∧ q < 1 ∧ ∀ k,
      ‖x k-z‖^2 ≤ q^k*‖x 0-z‖^2 ∧
      0 ≤ f (x k)-f z ∧
      f (x k)-f z ≤ (L : ℝ)/2*q^k*‖x 0-z‖^2 := by
  have hloc : IsLocalMin f z := Eventually.of_forall (fun y => hz (mem_univ y))
  have hgrad : gradient f z=0 := by
    simp only [gradient, hloc.fderiv_eq_zero, map_zero]
  refine ⟨strongConvex_rate_nonneg hm hL hstep, ?_, ?_⟩
  · have hp : 0 < a*(2*m*(L : ℝ)/(m+L)) := by positivity
    linarith
  · intro k
    have hd := hf.strongConvex_gradient_descent_rate hsc hm hL ha.le hstep hupdate hgrad k
    have hu := hf.upper_bound convex_univ (mem_univ z) (mem_univ (x k))
    simp only [hloc.fderiv_eq_zero, zero_apply, add_zero] at hu
    refine ⟨hd, sub_nonneg.mpr (hz (mem_univ _)), ?_⟩
    have hscaled := mul_le_mul_of_nonneg_left hd (show 0 ≤ (L : ℝ)/2 by positivity)
    nlinarith

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

theorem is_l_smooth_on.strongConvex_gradient_method_tendsto
    (hf : is_l_smooth_on f univ L) {m a : ℝ} (hsc : StrongConvexOn univ m f)
    (hm : 0 < m) (hL : 0 < L) (ha : 0 < a) (hstep : a ≤ 2/(m+L))
    (x0 : E) {z : E} (hz : IsMinOn f univ z) :
    Tendsto (gradient_method f (fun _ => a) x0) atTop (𝓝 z) := by
  have hloc : IsLocalMin f z := Eventually.of_forall (fun y => hz (mem_univ y))
  have hgrad : gradient f z = 0 := by
    simp only [gradient, hloc.fderiv_eq_zero, map_zero]
  exact hf.strongConvex_gradient_descent_tendsto hsc hm hL ha hstep
    (gradient_method_succ f (fun _ => a) x0) hgrad

theorem is_l_smooth_on.strongConvex_gradient_method_rates
    (hf : is_l_smooth_on f univ L) {m a : ℝ} (hsc : StrongConvexOn univ m f)
    (hm : 0 < m) (hL : 0 < L) (ha : 0 < a) (hstep : a ≤ 2/(m+L))
    (x0 : E) {z : E} (hz : IsMinOn f univ z) :
    let x := gradient_method f (fun _ => a) x0
    let q := 1-a*(2*m*(L : ℝ)/(m+L))
    0 ≤ q ∧ q < 1 ∧ ∀ k,
      ‖x k-z‖^2 ≤ q^k*‖x0-z‖^2 ∧
      0 ≤ f (x k)-f z ∧ f (x k)-f z ≤ (L : ℝ)/2*q^k*‖x0-z‖^2 := by
  simpa only [gradient_method_zero] using hf.strongConvex_gradient_descent_rates hsc hm hL ha hstep
    (gradient_method_succ f (fun _ => a) x0) hz

end
