/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Proximal.RealValued.Optimality
public import ReasLib.Optimization.Algorithms.Acceleration
import all ReasLib.Optimization.Algorithms.Internal.ObjectiveGap

/-!
# Accelerated proximal gradient with averaged iterates

For a convex composite objective, the method evaluates the smooth gradient at an
affine average of the current iterate and an auxiliary point. It takes a proximal step
from the auxiliary point and averages the result with the current iterate.

A one-step potential inequality telescopes under a recurrence on the averaging weights
and step sizes. Standard acceleration weights and an admissible constant step size give
an inverse-square objective gap and convergence of the objective values to the minimum.
-/

@[expose] public section

section
noncomputable section
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h : E → ℝ} {L : NNReal}

/- An accelerated prox step whose gradient is evaluated at the interpolated point.
The prox center is the auxiliary point; the exact residual is retained. -/
theorem is_l_smooth_on.averaged_proximal_gradient_step_potential (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {p y q v w : E} (hy : y=(1-θ) • p+θ • v)
    (hw : w ∈ prox[((a/θ) • h).toEReal] (v-(a/θ) • gradient f y))
    (hq : q=(1-θ) • p+θ • w) (z : E) :
    2*a*((f q+h q)-(f z+h z)-(1-θ)*((f p+h p)-(f z+h z))) ≤
      θ^2*(‖v-z‖^2-‖w-z‖^2)-θ^2*(1-(L : ℝ)*a)*‖w-v‖^2 := by
  let c := (1-θ) • p+θ • z
  have hjf := hc.2 (mem_univ p) (mem_univ z) (by linarith : 0 ≤ 1-θ) hθ.le (by ring : 1-θ+θ=1)
  have hjh := hh.2 (mem_univ p) (mem_univ w) (by linarith : 0 ≤ 1-θ) hθ.le (by ring : 1-θ+θ=1)
  rw [← hq] at hjh
  simp only [smul_eq_mul] at hjf hjh
  have hu := hf.upper_bound convex_univ (mem_univ y) (mem_univ q)
  rw [(hf.1 y (mem_univ y)).hasGradientAt.hasFDerivAt.fderiv] at hu
  simp only [toDual_apply_apply] at hu
  have hs := hc.firstOrder_of_hasFDerivAt (hf.1 y (mem_univ y)).hasGradientAt.hasFDerivAt
    (mem_univ y) (mem_univ c)
  simp only [toDual_apply_apply] at hs
  have hqc : q-c=θ • (w-z) := by rw [hq]; dsimp [c]; module
  have hqy : q-y=θ • (w-v) := by rw [hq, hy]; module
  have hi : inner ℝ (gradient f y) (q-y)-inner ℝ (gradient f y) (c-y)=
      θ*inner ℝ (gradient f y) (w-z) := by
    rw [← inner_sub_right]
    have he : q-y-(c-y)=q-c := by abel
    rw [he, hqc, inner_smul_right]
  rw [hqy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hu
  have hf' : f q-((1-θ)*f p+θ*f z) ≤
      θ*inner ℝ (gradient f y) (w-z)+(L : ℝ)/2*θ^2*‖w-v‖^2 := by
    rw [hqy] at hi
    dsimp [c] at hs hi
    nlinarith [hu, hs, hjf, hi]
  have hk := (mem_prox_toEReal_iff_dual_subgradient (f:=(a/θ) • h)
    (ConvexOn.smul (div_nonneg ha hθ.le) hh)).mp hw
  rw [← subdifferentialWithinAt_univ, mem_subdifferentialWithinAt] at hk
  have hk' := hk z (mem_univ z)
  simp only [Pi.smul_apply, smul_eq_mul, toDualMap_apply_apply] at hk'
  have he : v-(a/θ) • gradient f y-w=(v-w)-(a/θ) • gradient f y := by abel
  rw [he, inner_sub_left, real_inner_smul_left, ← neg_sub w z, inner_neg_right, inner_neg_right] at hk'
  have hklinear : (a/θ)*(h w-h z) ≤ inner ℝ (v-w) (w-z)-(a/θ)*inner ℝ (gradient f y) (w-z) := by
    linarith [hk']
  have hscaled := mul_le_mul_of_nonneg_left hklinear (sq_nonneg θ)
  have hh' : a*θ*(h w-h z) ≤ θ^2*inner ℝ (v-w) (w-z)-a*θ*inner ℝ (gradient f y) (w-z) := by
    convert! hscaled using 1 <;> field_simp [hθ.ne']
  have hm := mul_le_mul_of_nonneg_left hf' ha
  have hhh := mul_le_mul_of_nonneg_left hjh ha
  have hn : ‖v-z‖^2=‖w-v‖^2+2*inner ℝ (v-w) (w-z)+‖w-z‖^2 := by
    have hvz : v-z=(v-w)+(w-z) := by abel
    rw [hvz, norm_add_sq_real, norm_sub_rev v w]
  nlinarith [hm, hhh, hh', hn]

/- The interpolated-gradient auxiliary prox trajectory has a general variable-step rate. -/
theorem is_l_smooth_on.averaged_proximal_gradient_rate (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h) {a θ : ℕ → ℝ}
    (ha : ∀ k, 0 < a (k+1)) (hstep : ∀ k, (L : ℝ)*a (k+1) ≤ 1)
    (hθ : ∀ k, 0 < θ (k+1)) (hθ1 : ∀ k, θ (k+1) ≤ 1) (hinit : θ 1=1)
    (hrec : ∀ k, (1-θ (k+2))*a (k+2)/(θ (k+2))^2 ≤ a (k+1)/(θ (k+1))^2)
    {x y v : ℕ → E} (hy : ∀ k, y k=(1-θ (k+1)) • x k+θ (k+1) • v k)
    (hv : ∀ k, v (k+1) ∈ prox[((a (k+1)/θ (k+1)) • h).toEReal]
      (v k-(a (k+1)/θ (k+1)) • gradient f (y k)))
    (hx : ∀ k, x (k+1)=(1-θ (k+1)) • x k+θ (k+1) • v (k+1))
    {z : E} (hz : IsMinOn (f+h) univ z) (k : ℕ) :
    (f (x (k+1))+h (x (k+1)))-(f z+h z) ≤ (θ (k+1))^2/(2*a (k+1))*‖v 0-z‖^2 := by
  let g := fun n => (f (x n)+h (x n))-(f z+h z)
  let V := fun n => ‖v n-z‖^2
  let A := fun n => 2*a (n+1)/(θ (n+1))^2
  let B := fun n => 1-θ (n+1)
  have hs (n : ℕ) : A n*(g (n+1)-B n*g n) ≤ V n-V (n+1) := by
    have hp := hf.averaged_proximal_gradient_step_potential hc hh (ha n).le
      (hθ n) (hθ1 n) (hy n) (hv n) (hx n) z
    have hr : 0 ≤ (θ (n+1))^2*(1-(L : ℝ)*a (n+1))*‖v (n+1)-v n‖^2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hstep n))) (sq_nonneg _)
    have hb : 2*a (n+1)*(g (n+1)-B n*g n) ≤ (θ (n+1))^2*(V n-V (n+1)) := by
      dsimp [g, B, V]; linarith
    have hpos : 0 < (θ (n+1))^2 := sq_pos_of_pos (hθ n)
    dsimp [A]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hpos).mpr
    nlinarith [hb]
  have hc' (n : ℕ) : A (n+1)*B (n+1) ≤ A n := by
    have h := mul_le_mul_of_nonneg_left (hrec n) (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [A, B]
    convert! h using 1 <;> ring
  have hgap (n : ℕ) : 0 ≤ g (n+1) := sub_nonneg.mpr (hz (mem_univ _))
  have hb := weighted_potential_le_initial (g:=g) (V:=V) (A:=A) (B:=B)
    (by simp [B, hinit]) hgap hc' hs k
  have hv0 : 0 ≤ V (k+1) := sq_nonneg _
  have ha' : 0 < A k := by
    dsimp [A]
    exact div_pos (mul_pos (by norm_num) (ha k)) (sq_pos_of_pos (hθ k))
  have hd : g (k+1) ≤ V 0/A k := (le_div_iff₀ ha').mpr (by linarith)
  have he : V 0/A k=(θ (k+1))^2/(2*a (k+1))*V 0 := by dsimp [A]; field_simp
  rw [he] at hd
  exact hd

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- The averaged auxiliary-prox variant has the same explicit inverse-square
objective estimate and limit for its actual affine/proximal updates. -/
theorem is_l_smooth_on.averaged_proximal_gradient_standard_rate_and_tendsto
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) {x y v : ℕ → E}
    (hy : ∀ n, y n = (1-accelerationWeight n) • x n+accelerationWeight n • v n)
    (hv : ∀ n, v (n+1) ∈ prox[((a/accelerationWeight n) • h).toEReal]
      (v n-(a/accelerationWeight n) • gradient f (y n)))
    (hx : ∀ n, x (n+1) = (1-accelerationWeight n) • x n+accelerationWeight n • v (n+1))
    {z : E} (hz : IsMinOn (f+h) univ z) :
    (∀ n, (f (x (n+1))+h (x (n+1)))-(f z+h z) ≤
      2/(a*((n : ℝ)+2)^2)*‖v 0-z‖^2) ∧
      Tendsto (fun n => f (x n)+h (x n)) atTop (𝓝 (f z+h z)) := by
  let θ := fun n : ℕ => accelerationWeight (n-1)
  have hs (n : ℕ) : θ (n+1) = accelerationWeight n := by simp [θ]
  have hs2 (n : ℕ) : θ (n+2) = accelerationWeight (n+1) := by
    simp [θ, show n+2-1 = n+1 by omega]
  have hrec (n : ℕ) : (1-θ (n+2))*a/θ (n+2)^2 ≤ a/θ (n+1)^2 := by
    rw [hs2, hs]
    convert! mul_le_mul_of_nonneg_right (accelerationWeight_recurrence n) ha.le using 1 <;> ring
  have hr (n : ℕ) : (f (x (n+1))+h (x (n+1)))-(f z+h z) ≤
      accelerationWeight n^2/(2*a)*‖v 0-z‖^2 := by
    simpa only [hs] using hf.averaged_proximal_gradient_rate hc hh
      (a := fun _ => a) (θ := θ) (fun _ => ha) (fun _ => hstep)
      (fun n => by rw [hs]; exact accelerationWeight_pos n)
      (fun n => by rw [hs]; exact accelerationWeight_le_one n)
      (by simpa only [hs] using accelerationWeight_zero) hrec
      (by simpa only [hs] using hy) (by simpa only [hs] using hv)
      (by simpa only [hs] using hx) hz n
  constructor
  · intro n
    convert! hr n using 1
    have hd : (n : ℝ)+2 ≠ 0 := by positivity
    try dsimp [accelerationWeight]
    field_simp [ha.ne', hd]
  · apply objective_tendsto_of_gap_bound hz hr
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul] using
      ((accelerationWeight_tendsto_zero.pow 2).div_const (2*a)).mul_const (‖v 0-z‖^2)

end
