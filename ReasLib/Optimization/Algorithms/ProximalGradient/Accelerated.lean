/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Algorithms.ProximalGradient.Descent
public import ReasLib.Optimization.Algorithms.Acceleration
import all ReasLib.Optimization.Algorithms.Internal.ObjectiveGap

/-!
# Accelerated proximal gradient with variable steps

A proximal-gradient step taken at an interpolated point gives a potential
inequality with a squared step residual. For convex summands, a recurrence
on the interpolation weights and stepsizes telescopes the potential and
bounds the objective gap by the initial squared distance to a minimizer
times `θₖ² / (2 aₖ)`.

With constant stepsize and weights `2 / (k + 2)`, the gap decays quadratically
in the iteration index and the objective values converge to the minimum.
-/

@[expose] public section

section
noncomputable section
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h : E → ℝ} {L : NNReal}

/- An interpolated proximal-gradient step retains the exact stepsize residual.
The stepsize and interpolation weight may vanish. -/
theorem is_l_smooth_on.accelerated_proximal_gradient_step_potential (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {p y q v w : E} (hy : y=(1-θ) • p+θ • v)
    (hq : q ∈ prox[(a • h).toEReal] (y-a • gradient f y))
    (hw : q=(1-θ) • p+θ • w) (z : E) :
    2*a*((f q+h q)-(f z+h z)-(1-θ)*((f p+h p)-(f z+h z))) ≤
      θ^2*(‖v-z‖^2-‖w-z‖^2)-(1-(L : ℝ)*a)*‖q-y‖^2 := by
  let c := (1-θ) • p+θ • z
  have hj := (hc.add hh).2 (mem_univ p) (mem_univ z)
    (by linarith : 0 ≤ 1-θ) hθ (by ring : 1-θ+θ=1)
  simp only [Pi.add_apply, smul_eq_mul] at hj
  have hp := hf.proximal_gradient_step_potential hc hh ha hq c
  have hv : y-c=θ • (v-z) := by rw [hy]; dsimp [c]; module
  have hw' : q-c=θ • (w-z) := by rw [hw]; dsimp [c]; module
  rw [hv, hw', norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs] at hp
  have hj' := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*a by positivity)
  dsimp [c] at hp
  nlinarith [hp, hj']

/- A variable-step accelerated proximal trajectory obeys the weight-controlled rate. -/
theorem is_l_smooth_on.accelerated_proximal_gradient_rate (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h) {a θ : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hstep : ∀ k, (L : ℝ)*a k ≤ 1)
    (hθ : ∀ k, 0 < θ k) (hθ1 : ∀ k, θ k ≤ 1) (hinit : θ 0=1)
    (hrec : ∀ k, (1-θ (k+1))*a (k+1)/(θ (k+1))^2 ≤ a k/(θ k)^2)
    {x y v : ℕ → E} (hy : ∀ k, y k=(1-θ k) • x k+θ k • v k)
    (hx : ∀ k, x (k+1) ∈ prox[(a k • h).toEReal] (y k-a k • gradient f (y k)))
    (hv : ∀ k, x (k+1)=(1-θ k) • x k+θ k • v (k+1))
    {z : E} (hz : IsMinOn (f+h) univ z) (k : ℕ) :
    (f (x (k+1))+h (x (k+1)))-(f z+h z) ≤ (θ k)^2/(2*a k)*‖v 0-z‖^2 := by
  let g := fun n => (f (x n)+h (x n))-(f z+h z)
  let V := fun n => ‖v n-z‖^2
  let A := fun n => 2*a n/(θ n)^2
  let B := fun n => 1-θ n
  have hs (n : ℕ) : A n*(g (n+1)-B n*g n) ≤ V n-V (n+1) := by
    have hp := hf.accelerated_proximal_gradient_step_potential hc hh (ha n).le
      (hθ n).le (hθ1 n) (hy n) (hx n) (hv n) z
    have hr : 0 ≤ (1-(L : ℝ)*a n)*‖x (n+1)-y n‖^2 :=
      mul_nonneg (sub_nonneg.mpr (hstep n)) (sq_nonneg _)
    have hb : 2*a n*(g (n+1)-B n*g n) ≤ (θ n)^2*(V n-V (n+1)) := by
      dsimp [g, B, V]; linarith
    have hpos : 0 < (θ n)^2 := sq_pos_of_pos (hθ n)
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
  have he : V 0/A k=(θ k)^2/(2*a k)*V 0 := by dsimp [A]; field_simp
  rw [he] at hd
  exact hd

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- With the explicit weights `2/(k+2)`, accelerated PG has both an `O(k⁻²)`
objective bound and objective convergence. The weight recurrence and its limit
are proved here through the standard schedule, rather than assumed of the orbit. -/
theorem is_l_smooth_on.accelerated_proximal_gradient_standard_rate_and_tendsto
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) {x y v : ℕ → E}
    (hy : ∀ n, y n = (1-accelerationWeight n) • x n+accelerationWeight n • v n)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (y n-a • gradient f (y n)))
    (hv : ∀ n, x (n+1) = (1-accelerationWeight n) • x n+accelerationWeight n • v (n+1))
    {z : E} (hz : IsMinOn (f+h) univ z) :
    (∀ n, (f (x (n+1))+h (x (n+1)))-(f z+h z) ≤
      2/(a*((n : ℝ)+2)^2)*‖v 0-z‖^2) ∧
      Tendsto (fun n => f (x n)+h (x n)) atTop (𝓝 (f z+h z)) := by
  have hrec (n : ℕ) : (1-accelerationWeight (n+1))*a/accelerationWeight (n+1)^2 ≤
      a/accelerationWeight n^2 := by
    convert! mul_le_mul_of_nonneg_right (accelerationWeight_recurrence n) ha.le using 1 <;> ring
  have hr (n : ℕ) := hf.accelerated_proximal_gradient_rate hc hh
    (fun _ => ha) (fun _ => hstep) accelerationWeight_pos accelerationWeight_le_one
    accelerationWeight_zero hrec hy hx hv hz n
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
