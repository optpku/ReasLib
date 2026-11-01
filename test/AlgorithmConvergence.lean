/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
import ReasLib
import ReasLib.Optimization.Algorithms.GradientDescent.Convergence
import ReasLib.Optimization.Algorithms.ProximalGradient.ConvexConvergence
import ReasLib.Optimization.Algorithms.Feasibility.EuclideanGreedyLinearFeasibility
import ReasLib.Optimization.Algorithms.MirrorDescent.Convergence
import ReasLib.Optimization.Algorithms.MirrorDescent.NonEuclideanConvergence

open Set Filter Topology
noncomputable section

-- A user of the recursive GD definition supplies no candidate limit, no
-- bounded-orbit hypothesis and no independently proved update relation.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {L : NNReal} (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) (x0 : E)
    (hmin : ∃ z, IsMinOn f univ z) :
    ∃ p, IsMinOn f univ p ∧ Tendsto (gradient_method f (fun _ => a) x0) atTop (𝓝 p) :=
  hf.gradient_method_exists_minimizer_tendsto hc ha hstep x0 hmin

-- Finite-dimensional convex PG needs neither KL nor an assumed vanishing step.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f h : E → ℝ} {L : NNReal} (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    (hmin : ∃ z, IsMinOn (f+h) univ z) :
    ∃ p, IsMinOn (f+h) univ p ∧ Tendsto x atTop (𝓝 p) :=
  hf.proximal_gradient_exists_minimizer_tendsto hc hh ha hstep hx hmin

-- The corrected linear method constructs its own farthest-constraint selector.
example {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (hne : ∃ p, EuclideanGreedyLinearFeasibility.IsFeasible a b p)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ p, EuclideanGreedyLinearFeasibility.IsFeasible a b p ∧
      Tendsto (EuclideanGreedyLinearFeasibility.iterate a b hne x0) atTop (𝓝 p) :=
  EuclideanGreedyLinearFeasibility.iterate_tendsto_feasible a b hne x0

-- The predefined Mirror-C stepsize discharges both scalar-limit obligations.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g ω : E → ℝ} {x : ℕ → E} {s : ℕ → StrongDual ℝ E}
    {G : NNReal} {σ : ℝ}
    (h : is_mirror_c_trajectory f.toEReal g.toEReal ω.toEReal x s
      (mirror_descent_predefined_diminishing_stepsize G σ))
    (hG : 0 < (G : ℝ)) (hLip : LipschitzWith G f) (hg : ConvexOn ℝ univ g)
    (hσ : 0 < σ) (hω : StrongConvexOn univ σ ω) (hdω : Differentiable ℝ ω)
    {z : E} (hz : IsMinOn (f+g) univ z) :
    Tendsto (fun k => sInf {v | ∃ i ∈ Finset.range (k+1),
      f (x (i+1))+g (x (i+1)) = v}) atTop (𝓝 (f z+g z)) :=
  h.predefined_best_value_tendsto_real hG hLip hg hσ hω hdω hz

-- Non-Euclidean stationarity follows from a norming oracle and global smoothness.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {c : ℕ → E → E} {L : NNReal} {x0 : E}
    (hf : is_l_smooth_on f univ L) (hL : 0 < L)
    (hadm : NonEuclideanGradientMethod.IsAdmissible
      (fun u => NonEuclideanGradientMethod.normingDirections (fderiv ℝ f u))
      f c (fun _ => (L : ℝ)) x0) (hlower : BddBelow (range f)) :
    Tendsto (fun k => fderiv ℝ f (NonEuclideanGradientMethod.iterate f c (fun _ => (L : ℝ)) x0 k))
      atTop (𝓝 0) :=
  NonEuclideanGradientMethod.iterate_fderiv_tendsto_zero hf hL hadm hlower
