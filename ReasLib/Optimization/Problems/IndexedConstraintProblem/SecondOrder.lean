/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Problems.IndexedConstraintProblem.LagrangianHessian
public import ReasLib.Optimization.Problems.IndexedConstraintProblem.NullDirections
import ReasLib.Optimization.LineSearch.TaylorTrace
import ReasLib.Analysis.Calculus.TangentCone.LocalMin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Second-order sufficient conditions for indexed constraints

At a Karush–Kuhn–Tucker point, a nonzero linearized feasible direction with
nonpositive objective derivative must annihilate every tight inequality with a
positive multiplier. For a twice continuously differentiable objective and
constraints, strict positivity of the Lagrangian Hessian on these linearized null
directions yields a strict local minimum on the feasible set.

A second criterion tests the Hessian on every nonzero direction that annihilates
the equality constraints and the tight inequalities with positive multipliers.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 8.
-/

public section

open Filter InnerProductSpace
open scoped Gradient Topology

namespace ReasLib.IndexedConstraintProblem

variable {ι : Type*} [Fintype ι] {n : ℕ} {E I : Set ι}

/-- At a KKT point, a nonzero linearized feasible direction with nonpositive
objective derivative is a linearized null direction. -/
theorem IsEuclideanKKTPoint.mem_linearizedNullDirections_of_fderiv_nonpos
    {P : IndexedConstraintProblem ι (Fin n → ℝ) E I} {x d : Fin n → ℝ} {lam : ι → ℝ}
    (hk : P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam)
    (hf : DifferentiableAt ℝ P.objective x) (hc : P.HasDifferentiableConstraintsAt x)
    (hd : d ∈ P.linearizedFeasibleDirectionSet x) (hne : d ≠ 0)
    (hle : fderiv ℝ P.objective x d ≤ 0) : d ∈ P.linearizedNullDirections x lam := by
  classical
  obtain ⟨_, _, heq, hactive⟩ := (P.mem_linearizedFeasibleDirectionSet_iff_explicit x d).1 hd
  have hterm (i : ι) : 0 ≤ lam i * P.linearizedConstraintPairing x d i := by
    have hi : i ∈ E ∪ I := P.cover ▸ Set.mem_univ i
    rcases hi with he | hi
    · rw [heq i he, mul_zero]
    · by_cases hp : i ∈ P.positiveActiveInequalityIndices x lam
      · exact mul_nonneg (hk.2.1 i hi) (hactive i ((P.mem_positiveActiveInequalityIndices_iff x lam i).1 hp).1)
      · simp [hk.multiplier_eq_zero_of_not_mem_positiveActive hi hp]
  refine ⟨hd, hne, fun i hi ↦ ?_⟩
  rw [hk.objective_fderiv_eq_sum hf hc] at hle
  have hle' := Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i)
  exact (mul_eq_zero.mp (le_antisymm (hle'.trans hle) (hterm i))).resolve_left
    ((P.mem_positiveActiveInequalityIndices_iff x lam i).1 hi).2.ne'

/-- Upper Lagrangian comparisons along a shrinking sequence of directions at a KKT
point imply nonpositive Lagrangian curvature in the limit direction. -/
theorem lagrangianHessianQuadratic_nonpos_of_upper_trace
    (P : IndexedConstraintProblem ι (Fin n → ℝ) E I) (x d : Fin n → ℝ) (lam : ι → ℝ)
    (v : ℕ → Fin n → ℝ) (t : ℕ → ℝ)
    (hk : P.IsEuclideanKKTPoint (WithLp.toLp 2 x) lam)
    (hf : ContDiffAt ℝ 2 P.objective x) (hc : ∀ i, ContDiffAt ℝ 2 (P.constraint i) x)
    (ht : ∀ k, 0 < t k) (hv : Tendsto v atTop (nhds d)) (ht0 : Tendsto t atTop (nhds 0))
    (hupper : ∀ k, P.euclideanLagrangian lam (WithLp.toLp 2 (x + t k • v k)) ≤
      P.euclideanLagrangian lam (WithLp.toLp 2 x)) :
    P.lagrangianHessianQuadratic x lam d ≤ 0 := by
  have hcont : Continuous (fun y : Fin n → ℝ ↦ WithLp.toLp 2 y) := by fun_prop
  simpa only [hessian_def] using LineSearch.hessian_nonpos_of_upper_trace (P.euclideanLagrangian lam) _ _
    (fun k ↦ WithLp.toLp 2 (v k)) t (P.contDiffAt_euclideanLagrangian x lam hf hc)
    hk.2.2.1 ht ((hcont.tendsto d).comp hv) ht0 hupper

/-- Strict positivity of the Lagrangian Hessian on the linearized null directions at a
KKT point suffices for a strict local minimum on the feasible set. -/
theorem isStrictLocalMinOn_of_lagrangianHessian_pos
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar : Fin n → ℝ) (lamStar : ι → ℝ)
    (h_kkt : problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lamStar)
    (h_objective : ContDiffAt ℝ 2 problem.objective xStar)
    (h_constraints : ∀ i, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_positive :
      ∀ d ∈ problem.linearizedNullDirections xStar lamStar,
        0 < problem.lagrangianHessianQuadratic xStar lamStar d) :
    IsStrictLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar := by
  have hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet := h_kkt.1
  have h_objective_diff : DifferentiableAt ℝ problem.objective xStar :=
    h_objective.differentiableAt (by norm_num)
  have h_constraints_diff : problem.HasDifferentiableConstraintsAt xStar := by
    intro i
    exact (h_constraints i).differentiableAt (by norm_num)
  by_contra h_not
  rcases existsCounterexampleSequence_of_not_isStrictLocalMinOn hxStar h_not with ⟨xSeq, hxSeq⟩
  let badSet : Set (Fin n → ℝ) :=
    problem.toMinimizationProblem.feasibleSet ∩ {x : Fin n → ℝ | problem.objective x ≤ problem.objective xStar}
  have hxSeq_mem : ∀ k, xSeq k ∈ problem.toMinimizationProblem.feasibleSet := fun k ↦ (hxSeq k).1
  have hxSeq_ne : ∀ k, xSeq k ≠ xStar := fun k ↦ (hxSeq k).2.1
  have hxSeq_bound :
      ∀ k, ‖xSeq k - xStar‖ ≤ 1 / ((k : ℝ) + 1) := fun k ↦ (hxSeq k).2.2.1
  have hxSeq_le :
      ∀ k, problem.objective (xSeq k) ≤ problem.objective xStar := fun k ↦ (hxSeq k).2.2.2
  have hxSeq_bad : ∀ k, xSeq k ∈ badSet := fun k ↦ ⟨hxSeq_mem k, hxSeq_le k⟩
  have hxSeq_norm_tendsto :
      Tendsto (fun k ↦ ‖xSeq k - xStar‖) atTop (nhds (0 : ℝ)) := by
    -- The counterexample sequence lies in shrinking closed balls around `xStar`.
    refine squeeze_zero (fun k ↦ norm_nonneg _) hxSeq_bound tendsto_one_div_add_atTop_nhds_zero_nat
  have hxSeq_tendsto : Tendsto xSeq atTop (nhds xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using hxSeq_norm_tendsto
  rcases existsTendstoNormalizedDisplacementSubseq hxSeq_ne with ⟨d, hd_sphere, φ, hφ, hd_tendsto⟩
  have hsubseq_tendsto : Tendsto (xSeq ∘ φ) atTop (nhds xStar) :=
    hxSeq_tendsto.comp hφ.tendsto_atTop
  have hd_bad :
      d ∈ posTangentConeAt badSet xStar := by
    -- The normalized bad subsequence yields a tangent-cone direction of the bad set.
    refine memPosTangentConeAt_of_tendstoNormalizedDisplacement ?_ ?_ hsubseq_tendsto hd_tendsto
    · intro k
      exact hxSeq_bad (φ k)
    · intro k
      exact hxSeq_ne (φ k)
  have hd_feasible :
      d ∈ posTangentConeAt problem.toMinimizationProblem.feasibleSet xStar :=
    tangentConeAt_mono (fun x hx ↦ hx.1) hd_bad
  have hd_nonzero : d ≠ 0 := by
    have hd_norm : ‖d‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hd_sphere
    intro hd_zero
    simp [hd_zero] at hd_norm
  have hd_linearized :
      d ∈ problem.linearizedFeasibleDirectionSet xStar :=
    ReasLib.IndexedConstraintProblem.posTangentConeAt_subset_linearized_of_differentiable
      problem xStar hxStar h_constraints_diff hd_feasible
  have h_localMax_bad : IsLocalMaxOn problem.objective badSet xStar := by
    -- On the bad set, the objective is globally bounded above by `problem.objective xStar`.
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx.2
  have h_objective_nonpos :
      fderiv ℝ problem.objective xStar d ≤ 0 := by
    -- The local-maximum viewpoint on the bad set gives the nonpositive first-order pairing.
    exact h_localMax_bad.hasFDerivWithinAt_nonpos
      (h_objective_diff.hasFDerivAt.hasFDerivWithinAt) hd_bad
  have hd_null :
      d ∈ problem.linearizedNullDirections xStar lamStar := by
    -- KKT stationarity and the bad-set sign force the positive-active pairings to vanish.
    exact
      h_kkt.mem_linearizedNullDirections_of_fderiv_nonpos h_objective_diff h_constraints_diff hd_linearized hd_nonzero
        h_objective_nonpos
  let delta : ℕ → ℝ := fun k ↦ ‖xSeq (φ k) - xStar‖
  let dSeq : ℕ → Fin n → ℝ := fun k ↦ (delta k)⁻¹ • (xSeq (φ k) - xStar)
  have h_delta_pos : ∀ k, 0 < delta k := by
    intro k
    dsimp [delta]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hxSeq_ne (φ k)))
  have hdSeq_tendsto : Tendsto dSeq atTop (nhds d) := by
    simpa [dSeq, delta] using hd_tendsto
  have hdelta_tendsto : Tendsto delta atTop (nhds (0 : ℝ)) := by
    change Tendsto ((fun k ↦ ‖xSeq k - xStar‖) ∘ φ) atTop (nhds (0 : ℝ))
    exact hxSeq_norm_tendsto.comp hφ.tendsto_atTop
  have htrace_eq : ∀ k, xStar + delta k • dSeq k = xSeq (φ k) := by
    intro k
    have hk_ne : delta k ≠ 0 := by
      exact ne_of_gt (h_delta_pos k)
    dsimp [delta, dSeq]
    rw [smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
    simp [sub_eq_add_neg]
  have h_upper :
      ∀ k,
        problem.euclideanLagrangian lamStar (WithLp.toLp 2 (xStar + delta k • dSeq k)) ≤
          problem.euclideanLagrangian lamStar (WithLp.toLp 2 xStar) := by
    intro k
    -- The feasible counterexample sequence keeps both the objective and the Lagrangian
    -- below the base-point value.
    calc
      problem.euclideanLagrangian lamStar (WithLp.toLp 2 (xStar + delta k • dSeq k))
          = problem.euclideanLagrangian lamStar (WithLp.toLp 2 (xSeq (φ k))) := by
              rw [htrace_eq k]
      _ ≤ problem.objective (xSeq (φ k)) := by
            exact problem.lagrangian_le_objective (hxSeq_mem (φ k)) h_kkt.2.1
      _ ≤ problem.objective xStar := hxSeq_le (φ k)
      _ = problem.euclideanLagrangian lamStar (WithLp.toLp 2 xStar) := by
            symm
            change problem.lagrangian xStar lamStar = problem.objective xStar
            rw [problem.lagrangian_apply, sub_eq_self]
            apply Finset.sum_eq_zero
            intro i _
            have hi : i ∈ E ∪ I := problem.cover ▸ Set.mem_univ i
            rcases hi with he | hi
            · rw [h_kkt.eq_constraints i he, mul_zero]
            · exact h_kkt.2.2.2 i hi
  have h_hessian_nonpos :
      problem.lagrangianHessianQuadratic xStar lamStar d ≤ 0 := by
    -- Apply the sign-reversed Taylor expansion along the normalized counterexample trace.
    exact
      problem.lagrangianHessianQuadratic_nonpos_of_upper_trace
        xStar d lamStar dSeq delta h_kkt h_objective h_constraints h_delta_pos hdSeq_tendsto
        hdelta_tendsto h_upper
  exact (not_le_of_gt (h_positive d hd_null)) h_hessian_nonpos

/-- At a KKT pair `(xStar, lamStar)` where the objective and every constraint are twice
continuously differentiable at `xStar`, suppose the Lagrangian Hessian quadratic form is
strictly positive on every nonzero direction whose linearized pairings vanish on all
equalities and all active inequalities with strictly positive multipliers. Then `xStar`
is a strict local minimizer of the objective on the feasible set. -/
theorem isStrictLocalMinOn_of_lagrangianHessian_pos_on_eq_posActive
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar : Fin n → ℝ) (lamStar : ι → ℝ)
    (h_kkt : problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lamStar)
    (h_objective : ContDiffAt ℝ 2 problem.objective xStar)
    (h_constraints : ∀ i, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_positive :
      ∀ d : Fin n → ℝ,
        d ≠ 0 →
          (∀ i ∈ problem.equalityIndices, problem.linearizedConstraintPairing xStar d i = 0) →
          (∀ i ∈ problem.positiveActiveInequalityIndices xStar lamStar,
            problem.linearizedConstraintPairing xStar d i = 0) →
          0 < problem.lagrangianHessianQuadratic xStar lamStar d) :
    IsStrictLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar := by
  apply problem.isStrictLocalMinOn_of_lagrangianHessian_pos
    xStar lamStar h_kkt h_objective h_constraints
  intro d hd
  obtain ⟨_, _, hd_nonzero, h_pairing_zero, _⟩ :=
    (problem.mem_linearizedNullDirections_iff_explicit xStar lamStar d).1 hd
  exact h_positive d hd_nonzero
    (fun i hi ↦ h_pairing_zero i (Or.inl hi))
    (fun i hi ↦ h_pairing_zero i (Or.inr hi))

end ReasLib.IndexedConstraintProblem
