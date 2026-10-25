/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
module
public import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescent
public import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescentStrongConvex
public import ReasLib.Optimization.Algorithms.GradientDescent.GradientMethod
public import ReasLib.Analysis.MetricSpace.MinimizingSequence
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public section
noncomputable section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}

section Complete
variable [CompleteSpace E]

/-- Fixed positive-step convex GD has objective values tending to the minimum.
This is derived from the quantitative rate, with no assumed value convergence. -/
theorem is_l_smooth_on.gradient_descent_tendsto_value
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hupdate : ∀ n, x (n+1) = x n-a • gradient f (x n))
    {z : E} (hz : IsMinOn f univ z) :
    Tendsto (fun n => f (x n)) atTop (𝓝 (f z)) := by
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
  have hgap : Tendsto (fun n => f (x (n+1))-f z) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hz (mem_univ _)))
      (fun n => hf.gradient_descent_rate hc ha hstep hupdate n z) hlim
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [sub_add_cancel, zero_add] using hgap.add_const (f z)

end Complete
section Finite
variable [FiniteDimensional ℝ E]

/-- A finite-dimensional convex GD orbit converges to some minimizer.
The orbit's compactness follows from its update inequality, and its limiting
point is produced by the proof. No KL condition or preselected limit is needed. -/
theorem is_l_smooth_on.gradient_descent_exists_minimizer_tendsto
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hupdate : ∀ n, x (n+1) = x n-a • gradient f (x n))
    (hmin : ∃ z, IsMinOn f univ z) :
    ∃ p, IsMinOn f univ p ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨z, hz⟩ := hmin
  have hcont : Continuous f := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  apply exists_isMinOn_tendsto_of_fejer_of_tendsto_value hcont hz
    (hf.gradient_descent_tendsto_value hc ha hstep hupdate hz)
  intro p hp n
  have h := hf.gradient_step_potential hc ha.le hstep (x n) p
  rw [← hupdate n] at h
  have hg : 0 ≤ f (x (n+1))-f p := sub_nonneg.mpr (hp (mem_univ _))
  have hd : ‖x (n+1)-p‖^2 ≤ ‖x n-p‖^2 := by nlinarith
  simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hd

/-- The recursive gradient-method definition itself converges to a minimizer.
The update hypothesis is discharged by its recursion equation. -/
theorem is_l_smooth_on.gradient_method_exists_minimizer_tendsto
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) (x0 : E)
    (hmin : ∃ z, IsMinOn f univ z) :
    ∃ p, IsMinOn f univ p ∧
      Tendsto (gradient_method f (fun _ => a) x0) atTop (𝓝 p) := by
  exact hf.gradient_descent_exists_minimizer_tendsto hc ha hstep
    (gradient_method_succ f (fun _ => a) x0) hmin

/-- Strongly convex GD converges to the supplied minimizer. Stationarity is
derived by Fermat's theorem instead of being a separate algorithm assumption. -/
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
end Finite

section FiniteRates
variable [FiniteDimensional ℝ E]

/-- The actual recursive GD method has the conventional positive-index rate.
The comparison point need not minimize the objective. -/
theorem is_l_smooth_on.gradient_method_rate
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (x0 z : E) {k : ℕ} (hk : 1 ≤ k) :
    f (gradient_method f (fun _ => a) x0 k)-f z ≤ ‖x0-z‖^2/(2*a*(k : ℝ)) := by
  cases k with
  | zero => omega
  | succ n =>
    have hr := hf.gradient_descent_rate hc ha hstep
      (gradient_method_succ f (fun _ => a) x0) n z
    rw [gradient_method_zero] at hr
    exact hr.trans_eq (by
      simp only [Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring)

/-- The standard GD step `1/L` gives the explicit coefficient `L/(2k)`. -/
theorem is_l_smooth_on.gradient_method_inverse_smoothness_rate
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hL : 0 < L)
    (x0 z : E) {k : ℕ} (hk : 1 ≤ k) :
    f (gradient_method f (fun _ => 1/(L : ℝ)) x0 k)-f z ≤
      (L : ℝ)*‖x0-z‖^2/(2*(k : ℝ)) := by
  have hLr : (0 : ℝ) < L := hL
  have hr := hf.gradient_method_rate hc (one_div_pos.mpr hLr)
    (by simp [div_eq_mul_inv, ne_of_gt hLr]) x0 z hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact hr.trans_eq (by field_simp [ne_of_gt hLr, hk0])

/-- A concrete iteration budget guarantees the requested objective accuracy for
the recursive GD method. For positive epsilon, the budget is equivalently
`k ≥ ‖x0-z‖²/(2*a*epsilon)`; the theorem also includes the nonnegative gap. -/
theorem is_l_smooth_on.gradient_method_gap_le_of_iteration_budget
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) (x0 : E)
    {z : E} (hz : IsMinOn f univ z) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hbudget : ‖x0-z‖^2 ≤ 2*a*(k : ℝ)*ε) :
    0 ≤ f (gradient_method f (fun _ => a) x0 k)-f z ∧
      f (gradient_method f (fun _ => a) x0 k)-f z ≤ ε := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine ⟨sub_nonneg.mpr (hz (mem_univ _)), ?_⟩
  apply (hf.gradient_method_rate hc ha hstep x0 z hk).trans
  apply (div_le_iff₀ (show 0 < 2*a*(k : ℝ) by positivity)).mpr
  simpa only [mul_comm] using hbudget

/-- The recursive strongly convex GD method has explicit geometric distance and
objective bounds, including a verified contraction factor. -/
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
end FiniteRates
