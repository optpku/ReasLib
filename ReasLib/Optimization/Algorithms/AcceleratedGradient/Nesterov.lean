/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Descent
public import ReasLib.Optimization.Algorithms.Acceleration
import all ReasLib.Optimization.Algorithms.Internal.ObjectiveGap

/-!
# Accelerated gradient for smooth convex objectives

For a convex objective with an `L`-Lipschitz gradient, a step of size `1 / L` from
an affine interpolation point bounds the new objective gap by a weighted previous
gap and a difference of squared distances of the auxiliary iterates. The one-step
bound holds for weights in the closed unit interval.

A recurrence on the positive weights makes the resulting potential telescope.
Choosing the weights `2 / (n + 2)` yields an inverse-square objective gap bound
and convergence of the objective values to the minimum.
-/

@[expose] public section

section
noncomputable section
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L : NNReal}

/- An accelerated gradient step with an arbitrary convex interpolation weight.
The affine updates avoid division by the weight and include its endpoints. -/
theorem is_l_smooth_on.accelerated_gradient_step_potential (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) (hL : 0 < (L : ℝ)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {p y q v w : E} (hy : y = (1-θ) • p + θ • v)
    (hq : q = y - (1/(L : ℝ)) • gradient f y)
    (hw : q = (1-θ) • p + θ • w) (z : E) :
    f q-f z-(1-θ)*(f p-f z) ≤
      (L : ℝ)*θ^2/2*(‖v-z‖^2-‖w-z‖^2) := by
  let c := (1-θ) • p + θ • z
  have hj := hc.2 (mem_univ p) (mem_univ z) (by linarith : 0 ≤ 1-θ) hθ (by ring : 1-θ+θ=1)
  have hp := hf.gradient_step_potential hc (by positivity : 0 ≤ 1/(L : ℝ))
    (by rw [one_div, mul_inv_cancel₀ hL.ne']) y c
  rw [← hq] at hp
  have hv : y-c = θ • (v-z) := by rw [hy]; dsimp [c]; module
  have hw' : q-c = θ • (w-z) := by rw [hw]; dsimp [c]; module
  rw [hv, hw', norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs] at hp
  have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ (L : ℝ)/2 by positivity)
  have he : (L : ℝ)/2*(2*(1/(L : ℝ))*(f q-f c)) = f q-f c := by field_simp
  rw [he] at hm
  dsimp [c] at hm
  simp only [smul_eq_mul] at hj
  nlinarith [hj]

/- A weighted accelerated trajectory has a rate controlled by the squared weight.
Only positive-index weights are constrained; the comparison point minimizes `f`. -/
theorem is_l_smooth_on.accelerated_gradient_rate (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) (hL : 0 < (L : ℝ)) {θ : ℕ → ℝ}
    (hθ : ∀ k, 0 < θ (k+1)) (hθ1 : ∀ k, θ (k+1) ≤ 1) (hinit : θ 1 = 1)
    (hrec : ∀ k, (1-θ (k+2))/(θ (k+2))^2 ≤ 1/(θ (k+1))^2)
    {x y v : ℕ → E}
    (hy : ∀ k, y k = (1-θ (k+1)) • x k + θ (k+1) • v k)
    (hx : ∀ k, x (k+1) = y k - (1/(L : ℝ)) • gradient f (y k))
    (hv : ∀ k, x (k+1) = (1-θ (k+1)) • x k + θ (k+1) • v (k+1))
    {z : E} (hz : IsMinOn f univ z) (k : ℕ) :
    f (x (k+1))-f z ≤ (L : ℝ)/2*(θ (k+1))^2*‖v 0-z‖^2 := by
  let g := fun n => f (x n)-f z
  let V := fun n => ‖v n-z‖^2
  have hstep (n : ℕ) : g (n+1)-(1-θ (n+1))*g n ≤
      (L : ℝ)*(θ (n+1))^2/2*(V n-V (n+1)) :=
    hf.accelerated_gradient_step_potential hc hL (hθ n).le (hθ1 n) (hy n) (hx n) (hv n) z
  have hbound (n : ℕ) : g (n+1)/(θ (n+1))^2+(L : ℝ)/2*V (n+1) ≤ (L : ℝ)/2*V 0 := by
    induction n with
    | zero =>
      have hs := hstep 0
      simp only [Nat.zero_add, hinit, sub_self, zero_mul, one_pow, mul_one, sub_zero, div_one] at hs ⊢
      linarith
    | succ n ih =>
      have hs := hstep (n+1)
      have hp : 0 < (θ (n+2))^2 := sq_pos_of_pos (hθ (n+1))
      have hd := (div_le_div_iff_of_pos_right hp).mpr hs
      have he : (g (n+2)-(1-θ (n+2))*g (n+1))/(θ (n+2))^2 =
          g (n+2)/(θ (n+2))^2-((1-θ (n+2))/(θ (n+2))^2)*g (n+1) := by ring
      have he' : ((L : ℝ)*(θ (n+2))^2/2*(V (n+1)-V (n+2)))/(θ (n+2))^2 =
          (L : ℝ)/2*(V (n+1)-V (n+2)) := by field_simp [(hθ (n+1)).ne']
      have hg : 0 ≤ g (n+1) := sub_nonneg.mpr (hz (mem_univ _))
      have hm := mul_le_mul_of_nonneg_right (hrec n) hg
      change (g (n+2)-(1-θ (n+2))*g (n+1))/(θ (n+2))^2 ≤ _ at hd
      rw [he, he'] at hd
      change g (n+2)/(θ (n+2))^2+(L : ℝ)/2*V (n+2) ≤ _
      rw [one_div, ← div_eq_inv_mul] at hm
      linarith
  have hb := hbound k
  have hv0 : 0 ≤ (L : ℝ)/2*V (k+1) := mul_nonneg (by positivity) (sq_nonneg _)
  have hd : g (k+1)/(θ (k+1))^2 ≤ (L : ℝ)/2*V 0 := by linarith
  have hp : 0 < (θ (k+1))^2 := sq_pos_of_pos (hθ k)
  have hm := (div_le_iff₀ hp).mp hd
  dsimp [g, V] at hm
  nlinarith [hm]

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- Nesterov's smooth method with the standard explicit weights has an inverse-
square objective bound and objective convergence. No primal limit is claimed. -/
theorem is_l_smooth_on.accelerated_gradient_standard_rate_and_tendsto
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hL : 0 < (L : ℝ))
    {x y v : ℕ → E}
    (hy : ∀ n, y n = (1-accelerationWeight n) • x n+accelerationWeight n • v n)
    (hx : ∀ n, x (n+1) = y n-(1/(L : ℝ)) • gradient f (y n))
    (hv : ∀ n, x (n+1) = (1-accelerationWeight n) • x n+accelerationWeight n • v (n+1))
    {z : E} (hz : IsMinOn f univ z) :
    (∀ n, f (x (n+1))-f z ≤ 2*(L : ℝ)/((n : ℝ)+2)^2*‖v 0-z‖^2) ∧
      Tendsto (fun n => f (x n)) atTop (𝓝 (f z)) := by
  let θ := fun n : ℕ => accelerationWeight (n-1)
  have hs (n : ℕ) : θ (n+1) = accelerationWeight n := by simp [θ]
  have hs2 (n : ℕ) : θ (n+2) = accelerationWeight (n+1) := by
    simp [θ, show n+2-1 = n+1 by omega]
  have hr (n : ℕ) : f (x (n+1))-f z ≤
      (L : ℝ)/2*accelerationWeight n^2*‖v 0-z‖^2 := by
    simpa only [hs] using hf.accelerated_gradient_rate hc hL
      (θ := θ) (fun n => by rw [hs]; exact accelerationWeight_pos n)
      (fun n => by rw [hs]; exact accelerationWeight_le_one n)
      (by simpa only [hs] using accelerationWeight_zero)
      (fun n => by rw [hs2, hs]; exact accelerationWeight_recurrence n)
      (by simpa only [hs] using hy) hx (by simpa only [hs] using hv) hz n
  constructor
  · intro n
    convert hr n using 1
    have hd : (n : ℝ)+2 ≠ 0 := by positivity
    try dsimp [accelerationWeight]
    field_simp [hd]
  · apply objective_tendsto_of_gap_bound hz hr
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
      (accelerationWeight_tendsto_zero.pow 2).const_mul ((L : ℝ)/2) |>.mul_const (‖v 0-z‖^2)

end
