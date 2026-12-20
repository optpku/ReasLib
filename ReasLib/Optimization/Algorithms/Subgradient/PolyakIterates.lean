/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.Optimization.Algorithms.Subgradient.PolyakConvergence
public import ReasLib.Optimization.Problems.ConstrainedProblem
import Mathlib.Topology.Sequences
import ReasLib.Analysis.MetricSpace.Fejer

/-!
# Convergence of projected Polyak iterates

For projected subgradient iterates with Polyak stepsizes and bounded selected
subgradients, distance to each minimizer is nonincreasing. In finite
dimension this bounds the iterates in a compact ball, giving a cluster point.

Feasibility and convergence of the objective values imply that every cluster
point is a minimizer. Monotonicity of the distance to such a point then gives
convergence of the whole sequence to that minimizer.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

public section

universe u

open InnerProductSpace (toDualMap)

namespace ProjectedSubgradient.Polyak

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
variable (h_problem : IsConstrainedConvexProblem f C XStar fOpt)

/-- With bounded subgradients selected in the strong dual and Polyak stepsizes, each projected
subgradient step in a finite-dimensional real inner-product space weakly decreases the distance
to every point of the optimal set `XStar`. -/
theorem dist_succ_le
    (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)
    (h_bound : SubgradientNormBoundOn f C)
    (h_subgrad :
      let x := projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0
      ∀ n,
        toDualMap ℝ E (g n (x n)) ∈ strongDualSubdifferential f (x n : E))
    (h_polyak :
      let x := projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0
      ∀ n,
        t n = polyak_stepsize f fOpt (x n : E) (g n (x n)))
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    let x := projected_subgradient_method_iterate C h_problem.feasible_nonempty
      h_problem.feasible_closed h_problem.feasible_convex g t x0
    dist (x (k + 1)) xStar ≤ dist (x k) xStar := by
  let x := projected_subgradient_method C h_problem.feasible_nonempty
    h_problem.feasible_closed h_problem.feasible_convex g t x0
  -- Convert strong-dual membership to algebraic-dual membership for the descent estimate.
  have h_subgrad' :
      ∀ n,
        (toDualMap ℝ E (g n (x n)) : Module.Dual ℝ E) ∈ subdifferential f (x n : E) := by
    intro n
    simpa [mem_strongDualSubdifferential] using h_subgrad n
  have hsq :=
    ReasLib.Optimization.Algorithms.Subgradient.PolyakConvergence.projected_subgradient_method_sqdist_mono_of_polyak_stepsize
      (f := f) (C := C) (XStar := XStar) (fOpt := fOpt) (h_problem := h_problem)
      (g := g) (t := t) (x0 := x0) h_bound h_subgrad' h_polyak hxStar k
  -- Nonnegativity of norms turns the squared-distance inequality into a distance bound.
  have hnorm : ‖(x (k + 1) : E) - xStar‖ ≤ ‖(x k : E) - xStar‖ := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq
    exact hsq
  simpa [dist_eq_norm] using hnorm

/-- Projected subgradient iterates in a finite-dimensional real inner-product space with
bounded subgradients selected in the strong dual and Polyak stepsizes have a sequential cluster
point. The iterates stay in the closed ball centered at any optimizer with radius equal to its
distance from the starting point. -/
theorem exists_clusterPt
    (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)
    (h_bound : SubgradientNormBoundOn f C)
    (h_subgrad :
      let x := projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0
      ∀ n,
        toDualMap ℝ E (g n (x n)) ∈ strongDualSubdifferential f (x n : E))
    (h_polyak :
      let x := projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0
      ∀ n,
        t n = polyak_stepsize f fOpt (x n : E) (g n (x n))) :
    ∃ y : E, MapClusterPt y Filter.atTop
      (projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0) := by
  let x := projected_subgradient_method C h_problem.feasible_nonempty
    h_problem.feasible_closed h_problem.feasible_convex g t x0
  rcases h_problem.optimal_set_nonempty with ⟨xStar, hxStar⟩
  let r : ℝ := dist (x 0 : E) xStar
  have hball : ∀ n : ℕ, (x n : E) ∈ Metric.closedBall xStar r := by
    intro n
    have hdist : dist (x n : E) xStar ≤ dist (x 0 : E) xStar := by
      induction n with
      | zero =>
          exact le_rfl
      | succ n ih =>
          exact le_trans
            (dist_succ_le
              (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
              (h_subgrad := h_subgrad) (h_polyak := h_polyak) hxStar n)
            ih
    simpa [r, Metric.mem_closedBall] using hdist
  have hfreq :
      ∃ᶠ n in Filter.atTop, (x n : E) ∈ Metric.closedBall xStar r :=
    (Filter.Eventually.of_forall hball).frequently
  rcases (isCompact_closedBall xStar r).exists_mapClusterPt_of_frequently hfreq with
    ⟨y, -, hy⟩
  exact ⟨y, hy⟩

/-- Every sequential cluster point of projected subgradient iterates with bounded subgradients
selected in the strong dual and Polyak stepsizes in a finite-dimensional real inner-product
space belongs to the optimal set `XStar`. -/
theorem mem_optimal_of_clusterPt
    (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) {y : E}
    (h_bound : SubgradientNormBoundOn f C)
    (h_subgrad :
      let x := projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0
      ∀ n,
        toDualMap ℝ E (g n (x n)) ∈ strongDualSubdifferential f (x n : E))
    (h_polyak :
      let x := projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0
      ∀ n,
        t n = polyak_stepsize f fOpt (x n : E) (g n (x n)))
    (hyCluster : MapClusterPt y Filter.atTop
      (projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0)) :
    y ∈ XStar := by
  let x := projected_subgradient_method C h_problem.feasible_nonempty
    h_problem.feasible_closed h_problem.feasible_convex g t x0
  have h_subgrad' :
      ∀ n,
        (toDualMap ℝ E (g n (x n)) : Module.Dual ℝ E) ∈ subdifferential f (x n : E) := by
    intro n
    simpa [mem_strongDualSubdifferential] using h_subgrad n
  have hyC : y ∈ C := by
    -- Closedness of the feasible set transfers feasibility from the whole trajectory to the
    -- cluster point.
    refine h_problem.feasible_closed.mem_of_mapClusterPt hyCluster ?_
    exact Filter.Eventually.of_forall fun n => (x n).property
  have hyInterior : y ∈ interior (effective_domain f) :=
    h_problem.feasible_subset_interior_effective_domain hyC
  have hcont :
      ContinuousAt (fun z : E ↦ (f z).toReal) y :=
    h_problem.continuousAt_toReal hyInterior
  have hobj :
      Filter.Tendsto (fun n ↦ (f (x n : E)).toReal) Filter.atTop (nhds fOpt) :=
    ReasLib.Optimization.Algorithms.Subgradient.PolyakConvergence.projected_subgradient_method_objective_tendsto_of_polyak_stepsize
      (f := f) (C := C) (XStar := XStar) (fOpt := fOpt) (h_problem := h_problem)
      (g := g) (t := t) (x0 := x0) h_bound h_subgrad' h_polyak
  obtain ⟨ψ, hψmono, hψtendsto⟩ := MapClusterPt.tendsto_subseq hyCluster
  have hsubseq_obj :
      Filter.Tendsto (fun n ↦ (f (x (ψ n) : E)).toReal) Filter.atTop (nhds fOpt) :=
    hobj.comp hψmono.tendsto_atTop
  have hsubseq_cont :
      Filter.Tendsto (fun n ↦ (f (x (ψ n) : E)).toReal) Filter.atTop (nhds ((f y).toReal)) := by
    -- The subsequence converges to `y`, so continuity identifies the objective limit there.
    simpa [Function.comp] using! hcont.tendsto.comp hψtendsto
  have hyOpt : (f y).toReal = fOpt :=
    tendsto_nhds_unique hsubseq_cont hsubseq_obj
  exact h_problem.mem_optimal_of_toReal_eq hyC hyOpt

/-- In a finite-dimensional real inner-product space, the projected subgradient sequence of
a constrained convex problem converges to a point of `XStar` when subgradients are bounded,
every direction represents a strong-dual subgradient, and the stepsizes follow Polyak's rule. -/
theorem tendsto_optimal
    (h_bound : SubgradientNormBoundOn f C)
    (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)
    (h_subgrad :
      let x := projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0
      ∀ n,
        toDualMap ℝ E (g n (x n)) ∈ strongDualSubdifferential f (x n : E))
    (h_polyak :
      let x := projected_subgradient_method C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0
      ∀ n,
        t n = polyak_stepsize f fOpt (x n : E) (g n (x n))) :
    ∃ xStar : E,
      xStar ∈ XStar ∧
        Filter.Tendsto
          (projected_subgradient_method_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex g t x0) Filter.atTop (nhds xStar) := by
  let x := projected_subgradient_method C h_problem.feasible_nonempty
    h_problem.feasible_closed h_problem.feasible_convex g t x0
  have hFejer : ∀ y ∈ XStar, ∀ k : ℕ, dist (x (k + 1) : E) y ≤ dist (x k : E) y := by
    intro y hy k
    exact dist_succ_le
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      (h_subgrad := h_subgrad) (h_polyak := h_polyak) hy k
  have hlimitPoints_subset :
      {y : E | MapClusterPt y Filter.atTop (fun n ↦ (x n : E))} ⊆ XStar := by
    intro y hy
    -- Every cluster point is feasible, continuity transfers the objective limit, and the
    -- resulting feasible minimizer lies in `XStar`.
    exact mem_optimal_of_clusterPt
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      (h_subgrad := h_subgrad) (h_polyak := h_polyak) hy
  have hlimitPoint : ∃ y : E, MapClusterPt y Filter.atTop (fun n ↦ (x n : E)) :=
    exists_clusterPt
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      (h_subgrad := h_subgrad) (h_polyak := h_polyak)
  obtain ⟨xStar, hxStarCluster, hxStarTendsto⟩ :=
    tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo hFejer hlimitPoints_subset hlimitPoint
  exact ⟨xStar, hlimitPoints_subset hxStarCluster, hxStarTendsto⟩

end ProjectedSubgradient.Polyak
