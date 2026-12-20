/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Continuous
public import ReasLib.Analysis.MetricSpace.MinimizingSequence
public import ReasLib.Optimization.Algorithms.GradientDescent.Descent
public import ReasLib.Optimization.Algorithms.GradientDescent.Rate
public import ReasLib.Optimization.Algorithms.GradientDescent.StrongConvex
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration

/-!
# Convergence of fixed-step gradient descent

For a globally convex objective with an `L`-Lipschitz gradient, a fixed
step size `a > 0` with `La ≤ 1` gives convergence of objective values
to the minimum whenever it is attained. In finite dimensions, the
iterates are Fejér monotone with respect to the minimizer set and
converge to a minimizer. The iterate convergence result applies both
to a sequence satisfying the update equation and to the
`gradient_method` recurrence.
-/

@[expose] public section
noncomputable section
section
open Set Filter Topology InnerProductSpace
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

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

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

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

/- The recursive gradient-method definition itself converges to a minimizer.
The update hypothesis is discharged by its recursion equation. -/

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

theorem is_l_smooth_on.gradient_method_exists_minimizer_tendsto
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) (x0 : E)
    (hmin : ∃ z, IsMinOn f univ z) :
    ∃ p, IsMinOn f univ p ∧
      Tendsto (gradient_method f (fun _ => a) x0) atTop (𝓝 p) := by
  exact hf.gradient_descent_exists_minimizer_tendsto hc ha hstep
    (gradient_method_succ f (fun _ => a) x0) hmin

/- Strongly convex GD converges to the supplied minimizer. Stationarity is
derived by Fermat's theorem instead of being a separate algorithm assumption. -/

end
