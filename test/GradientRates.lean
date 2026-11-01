/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
import ReasLib
import ReasLib.Optimization.Algorithms.GradientDescent.Convergence
import ReasLib.Optimization.Algorithms.GradientDescent.Rate
import ReasLib.Optimization.Algorithms.GradientDescent.StrongConvex
import ReasLib.Optimization.Algorithms.ProximalGradient.ConvexConvergence
import ReasLib.Optimization.Algorithms.ProximalGradient.ConvexRate

open Set
noncomputable section

section GD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ} {L : NNReal}

-- The defined algorithm, rather than a sequence with an assumed rate.
example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hL : 0 < L)
    (x0 z : E) {k : ℕ} (hk : 1 ≤ k) :
    f (gradient_method f (fun _ => 1/(L : ℝ)) x0 k)-f z ≤
      (L : ℝ)*‖x0-z‖^2/(2*(k : ℝ)) :=
  hf.gradient_method_inverse_smoothness_rate hc hL x0 z hk

-- Convert a usual complexity inequality to the library's iteration budget.
example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) (x0 : E)
    {z : E} (hz : IsMinOn f univ z) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k) (hkε : ‖x0-z‖^2/(2*a*ε) ≤ (k : ℝ)) :
    0 ≤ f (gradient_method f (fun _ => a) x0 k)-f z ∧
      f (gradient_method f (fun _ => a) x0 k)-f z ≤ ε := by
  apply hf.gradient_method_gap_le_of_iteration_budget hc ha hstep x0 hz hk
  have hb := (div_le_iff₀ (show 0 < 2*a*ε by positivity)).mp hkε
  nlinarith [hb]

-- Constants and indexing: unit step, initial squared distance at most one,
-- and 500 updates certify an objective gap at most 1/1000.
example (hf : is_l_smooth_on f univ 1) (hc : ConvexOn ℝ univ f) (x0 : E)
    {z : E} (hz : IsMinOn f univ z) (hd : ‖x0-z‖^2 ≤ 1) :
    0 ≤ f (gradient_method f (fun _ => 1) x0 500)-f z ∧
      f (gradient_method f (fun _ => 1) x0 500)-f z ≤ 1/1000 := by
  apply hf.gradient_method_gap_le_of_iteration_budget hc (by norm_num) (by norm_num) x0 hz
    (by norm_num)
  convert hd using 1
  norm_num

-- For the balanced strong-convexity step, the familiar squared factor is
-- ((L-m)/(L+m))². Both distance and objective rates refer to the actual method.
example (hf : is_l_smooth_on f univ L) {m : ℝ} (hsc : StrongConvexOn univ m f)
    (hm : 0 < m) (hL : 0 < L) (x0 : E) {z : E} (hz : IsMinOn f univ z) (k : ℕ) :
    let x := gradient_method f (fun _ => 2/(m+L)) x0
    ‖x k-z‖^2 ≤ (((L : ℝ)-m)/(L+m))^(2*k)*‖x0-z‖^2 ∧
      0 ≤ f (x k)-f z ∧
      f (x k)-f z ≤ (L : ℝ)/2*(((L : ℝ)-m)/(L+m))^(2*k)*‖x0-z‖^2 := by
  have hs : 0 < m+(L : ℝ) := add_pos hm (show (0 : ℝ) < L from hL)
  have hr := hf.strongConvex_gradient_method_rates hsc hm hL
    (div_pos (by norm_num) hs) le_rfl x0 hz
  have heq : 1-2/(m+(L : ℝ))*(2*m*(L : ℝ)/(m+L)) =
      (((L : ℝ)-m)/(L+m))^2 := by
    field_simp [ne_of_gt hs, ne_of_gt (show 0 < (L : ℝ)+m by linarith)]
    ring
  have hp : (1-2/(m+(L : ℝ))*(2*m*(L : ℝ)/(m+L)))^k =
      (((L : ℝ)-m)/(L+m))^(2*k) := by rw [heq, pow_mul]
  simpa only [hp] using hr.2.2 k
end GD

section PG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {f h : E → ℝ} {L : NNReal}

-- The PG assumption is precisely its proximal update; the rate is a conclusion.
example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    (hh : ConvexOn ℝ univ h) (hL : 0 < L) {x : ℕ → E}
    (hx : ∀ n, x (n+1) ∈ prox[((1/(L : ℝ)) • h).toEReal]
      (x n-(1/(L : ℝ)) • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ f (x k)+h (x k)-(f z+h z) ∧
      f (x k)+h (x k)-(f z+h z) ≤ (L : ℝ)*‖x 0-z‖^2/(2*(k : ℝ)) :=
  hf.proximal_gradient_inverse_smoothness_gap_bounds hc hh hL hx hz hk

example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    (hh : ConvexOn ℝ univ h) {x : ℕ → E} {a : ℝ} (ha : 0 < a)
    (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k) (hkε : ‖x 0-z‖^2/(2*a*ε) ≤ (k : ℝ)) :
    0 ≤ f (x k)+h (x k)-(f z+h z) ∧ f (x k)+h (x k)-(f z+h z) ≤ ε := by
  apply hf.proximal_gradient_gap_le_of_iteration_budget hc hh ha hstep hx hz hk
  have hb := (div_le_iff₀ (show 0 < 2*a*ε by positivity)).mp hkε
  nlinarith [hb]

example (hf : is_l_smooth_on f univ 1) (hc : ConvexOn ℝ univ f)
    (hh : ConvexOn ℝ univ h) {x : ℕ → E}
    (hx : ∀ n, x (n+1) ∈ prox[h.toEReal] (x n-gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) (hd : ‖x 0-z‖^2 ≤ 1) :
    0 ≤ f (x 500)+h (x 500)-(f z+h z) ∧
      f (x 500)+h (x 500)-(f z+h z) ≤ 1/1000 := by
  apply hf.proximal_gradient_gap_le_of_iteration_budget hc hh (a := 1) (by norm_num)
    (by norm_num) (by simpa using hx) hz (by norm_num)
  convert hd using 1
  norm_num
end PG
