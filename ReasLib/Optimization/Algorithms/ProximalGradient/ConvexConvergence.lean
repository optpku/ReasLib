/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import ReasLib.Analysis.MetricSpace.MinimizingSequence
public import ReasLib.Optimization.Algorithms.ProximalGradient.AcceleratedProximalGradient
public import ReasLib.Optimization.Algorithms.ProximalGradient.AveragedProximalGradient
public import ReasLib.Optimization.Algorithms.ProximalGradient.NesterovSmooth
public import ReasLib.Optimization.Algorithms.Stepsize.Acceleration

@[expose] public section

section
noncomputable section
open Set Filter Topology InnerProductSpace

private lemma objective_tendsto_of_gap_bound {X : Type*} {F : X → ℝ}
    {x : ℕ → X} {z : X} {b : ℕ → ℝ} (hz : IsMinOn F univ z)
    (hbound : ∀ n, F (x (n+1))-F z ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => F (x n)) atTop (𝓝 (F z)) := by
  have hg : Tendsto (fun n => F (x (n+1))-F z) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hz (mem_univ _))) hbound hb
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [sub_add_cancel, zero_add] using hg.add_const (F z)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}

section Complete
variable [CompleteSpace E]

/-- Convex PG objective values converge to the minimum as a consequence of its
positive fixed-step update and the inverse-time rate. -/
theorem is_l_smooth_on.proximal_gradient_tendsto_value
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) :
    Tendsto (fun n => f (x n)+h (x n)) atTop (𝓝 (f z+h z)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ =>
      1/(2*((n : ℝ)+1)*a)*‖x 0-z‖^2) atTop (𝓝 0) := by
    convert hn.const_div_atTop (‖x 0-z‖^2/(2*a)) using 1
    funext n
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  exact objective_tendsto_of_gap_bound hz
    (fun n => hf.proximal_gradient_rate hc hh ha hstep hx n z) hlim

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
    convert mul_le_mul_of_nonneg_right (accelerationWeight_recurrence n) ha.le using 1 <;> ring
  have hr (n : ℕ) := hf.accelerated_proximal_gradient_rate hc hh
    (fun _ => ha) (fun _ => hstep) accelerationWeight_pos accelerationWeight_le_one
    accelerationWeight_zero hrec hy hx hv hz n
  constructor
  · intro n
    convert hr n using 1
    have hd : (n : ℝ)+2 ≠ 0 := by positivity
    try dsimp [accelerationWeight]
    field_simp [ha.ne', hd]
  · apply objective_tendsto_of_gap_bound hz hr
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul] using
      ((accelerationWeight_tendsto_zero.pow 2).div_const (2*a)).mul_const (‖v 0-z‖^2)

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
    convert mul_le_mul_of_nonneg_right (accelerationWeight_recurrence n) ha.le using 1 <;> ring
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
    convert hr n using 1
    have hd : (n : ℝ)+2 ≠ 0 := by positivity
    try dsimp [accelerationWeight]
    field_simp [ha.ne', hd]
  · apply objective_tendsto_of_gap_bound hz hr
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul] using
      ((accelerationWeight_tendsto_zero.pow 2).div_const (2*a)).mul_const (‖v 0-z‖^2)

end Complete
section Finite
variable [FiniteDimensional ℝ E]

/-- Convex finite-dimensional PG converges to an actual minimizer, without a KL
assumption. Fejér monotonicity supplies boundedness; convexity supplies objective
continuity. The limit is obtained from the orbit, not supplied as a hypothesis. -/
theorem is_l_smooth_on.proximal_gradient_exists_minimizer_tendsto
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    (hmin : ∃ z, IsMinOn (f+h) univ z) :
    ∃ p, IsMinOn (f+h) univ p ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨z, hz⟩ := hmin
  have hcont : Continuous (f+h) := continuousOn_univ.mp ((hc.add hh).continuousOn isOpen_univ)
  apply exists_isMinOn_tendsto_of_fejer_of_tendsto_value hcont hz
    (hf.proximal_gradient_tendsto_value hc hh ha hstep hx hz)
  intro p hp n
  have hd := hf.proximal_gradient_step_potential hc hh ha.le (hx n) p
  have hgap : 0 ≤ f (x (n+1))+h (x (n+1))-(f p+h p) :=
    sub_nonneg.mpr (hp (mem_univ _))
  have hres : 0 ≤ (1-(L : ℝ)*a)*‖x (n+1)-x n‖^2 :=
    mul_nonneg (sub_nonneg.mpr hstep) (sq_nonneg _)
  have hsq : ‖x (n+1)-p‖^2 ≤ ‖x n-p‖^2 := by nlinarith
  simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
end Finite

section CompleteRates
variable [CompleteSpace E]

/-- Convex PG has a nonnegative objective gap bounded by the explicit `1/(2ak)`
constant at every positive iterate. No value or primal convergence is assumed. -/
theorem is_l_smooth_on.proximal_gradient_gap_bounds
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ ‖x 0-z‖^2/(2*a*(k : ℝ)) := by
  refine ⟨sub_nonneg.mpr (hz (mem_univ _)), ?_⟩
  cases k with
  | zero => omega
  | succ n =>
    exact (hf.proximal_gradient_rate hc hh ha hstep hx n z).trans_eq (by
      simp only [Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring)

/-- The standard PG step `1/L` has the explicit `L/(2k)` gap coefficient. -/
theorem is_l_smooth_on.proximal_gradient_inverse_smoothness_gap_bounds
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    (hL : 0 < L) {x : ℕ → E}
    (hx : ∀ n, x (n+1) ∈ prox[((1/(L : ℝ)) • h).toEReal]
      (x n-(1/(L : ℝ)) • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ (L : ℝ)*‖x 0-z‖^2/(2*(k : ℝ)) := by
  have hLr : (0 : ℝ) < L := hL
  have hr := hf.proximal_gradient_gap_bounds hc hh (one_div_pos.mpr hLr)
    (by simp [div_eq_mul_inv, ne_of_gt hLr]) hx hz hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact ⟨hr.1, hr.2.trans_eq (by field_simp [ne_of_gt hLr, hk0])⟩

/-- A finite iteration budget gives an explicit convex-PG accuracy guarantee. -/
theorem is_l_smooth_on.proximal_gradient_gap_le_of_iteration_budget
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hbudget : ‖x 0-z‖^2 ≤ 2*a*(k : ℝ)*ε) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ ε := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr := hf.proximal_gradient_gap_bounds hc hh ha hstep hx hz hk
  refine ⟨hr.1, hr.2.trans ?_⟩
  apply (div_le_iff₀ (show 0 < 2*a*(k : ℝ) by positivity)).mpr
  simpa only [mul_comm] using hbudget
end CompleteRates
