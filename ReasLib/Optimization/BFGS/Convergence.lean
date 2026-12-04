/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Optimization.BFGS.Trajectory
public import ReasLib.Optimization.LineSearch.Convergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A lower bound on the Q-order of BFGS

A nonterminating BFGS trajectory with exact line search that converges to
a nondegenerate minimizer of a smooth, globally strongly convex objective
has Q-order at least one. The proof identifies the minimizer as a critical
point and applies the general exact-line-search bound to the BFGS
recurrence.

## References

* Benqi Liu, Chenyi Li, and Zaiwen Wen, *The Minimum Q-Order of BFGS with Exact
  Line Search Is One* (2026), arXiv:2609.00596.
-/

public section

open scoped ContDiff EuclideanSpace Topology

namespace BFGS

namespace IsTrajectory

/-- Every nonterminating convergent exact-line-search BFGS trajectory for a smooth
globally strongly convex objective at a nondegenerate minimizer has Q-order at least
one. -/
theorem one_le_order {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (B₀ : Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (α : ℕ → ℝ) (m : ℝ) (h_m : 0 < m)
    (h_smooth : ContDiff ℝ ⊤ F) (h_strongConvex : StrongConvexOn Set.univ m F)
    (h_min : IsMinOn F Set.univ xStar)
    (h_hessian : (ConvexAnalysis.hessian F xStar).PosDef)
    (h_run : BFGS.IsTrajectory F B₀ x B α) (h_ne : ∀ k, x k ≠ xStar)
    (h_tendsto : Filter.Tendsto x Filter.atTop (𝓝 xStar)) :
    (1 : ENNReal) ≤ QConvergence.order x xStar := by
  -- Fermat's theorem turns global minimality into the critical-point hypothesis.
  have h_gradient : gradient F xStar = 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, map_zero]
    exact IsLocalMin.fderiv_eq_zero (h_min.isLocalMin (by simp))
  have h_hessian' : Matrix.PosDef
      ((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (gradient F) xStar)) := by
    rw [← ConvexAnalysis.toEuclideanCLM_hessian F xStar]
    simpa only [StarAlgEquiv.symm_apply_apply] using h_hessian
  have h_recurrence : ∀ k, x (k + 1) =
      x k + α k • searchDirection (B k) (gradient F (x k)) :=
    (isTrajectory_iff F B₀ x B α).mp h_run |>.2.2.2.2.1
  -- Package every BFGS step as an exact line-search step for the analytic theorem.
  have h_step : ∀ k, ∃ (d : EuclideanSpace ℝ (Fin n)) (a : ℝ),
      LineSearch.IsExact F (x k) d a ∧ x (k + 1) = x k + a • d := by
    intro k
    exact ⟨searchDirection (B k) (gradient F (x k)), α k,
      h_run.exact k, h_recurrence k⟩
  have h_order : QConvergence.HasOrderAtLeast x xStar 1 := by
    have hTwoLeAnalytic : (2 : ℕ∞ω) ≤ ⊤ := by norm_num
    exact LineSearch.hasOrderAtLeast_one F xStar x
      (h_smooth.contDiffAt.of_le hTwoLeAnalytic) h_gradient h_hessian'
      h_tendsto (Filter.Eventually.of_forall h_ne) h_step
  -- Exponent one belongs to the set whose supremum defines Q-order.
  rw [QConvergence.order_def]
  apply le_sSup
  exact ⟨1, (QConvergence.mem_admissibleExponents x xStar 1).mpr h_order,
    ENNReal.ofReal_one⟩

end IsTrajectory

end BFGS
