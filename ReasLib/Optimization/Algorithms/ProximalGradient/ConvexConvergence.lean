/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import ReasLib.Analysis.MetricSpace.MinimizingSequence
public import ReasLib.Optimization.Algorithms.ProximalGradient.ConvexRate
import all ReasLib.Optimization.Algorithms.Internal.ObjectiveGap

@[expose] public section
noncomputable section
section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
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

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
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

end
