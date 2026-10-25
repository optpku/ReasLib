/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Yuxuan Wu, Shengyang Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Shengyang Xu
-/
module
public import ReasLib.Analysis.Calculus.LSmooth.StrongConvex
public import ReasLib.Analysis.Convex.StrongConvex
public import ReasLib.Analysis.Calculus.LSmooth.Cocoercive
public import ReasLib.Analysis.Calculus.Gradient.Quadratic
public import ReasLib.Analysis.Calculus.Gradient.Add
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Strongly convex smooth gradient steps

Two-point stability is separate from the trajectory and stationary-point assumptions.
No relation between the strong convexity and smoothness constants is assumed.
-/
public section
noncomputable section
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {m : ℝ} {L : NNReal}

/-- A strongly convex smooth gradient step contracts squared distances between two inputs. -/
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

/-- An explicit gradient trajectory has a geometric squared-distance bound to a stationary point. -/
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
