/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Likelihood.Poisson.Shifted
public import ReasLib.Optimization.Duality.FeasibleSet
import ReasLib.Probability.PoissonLikelihood
import ReasLib.Analysis.Matrix.QuadraticAffine
import ReasLib.Analysis.InnerProductSpace.OrthantProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimizing the coordinate-shifted Poisson objective

Positive shifted predictions give continuity on the feasible set. On the nonnegative
orthant, the quadratic regularizer supplies strict convexity and growth at infinity
when its weight is positive, yielding a unique minimizer.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace PoissonInverse

/-- The coordinate-shifted Poisson objective is continuous on any set where every
shifted prediction is positive. -/
lemma continuousOn_coordinateShiftedObjective
    (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n)))
    (hpos :
      ∀ f : EuclideanSpace ℝ (Fin n),
        f ∈ s →
          ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    ContinuousOn (coordinateShiftedObjective n K d σ2 α)
      s := by
  let argTerm : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i f ↦ Matrix.toEuclideanLin K f i + σ2
  let logTerm : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i f ↦ (max (d i) 0 + σ2) * Real.log (argTerm i f)
  have hargCont : ∀ i : Fin n, ContinuousOn (argTerm i) s := by
    intro i
    exact
      (((PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i).comp
          (Matrix.toEuclideanLin K).toContinuousLinearMap.continuous).add
        continuous_const).continuousOn
  have hlogCont : ∀ i : Fin n, ContinuousOn (logTerm i) s := by
    intro i
    have hlog :
        ContinuousOn (fun f : EuclideanSpace ℝ (Fin n) ↦ Real.log (argTerm i f)) s := by
      exact (hargCont i).log (fun f hf ↦ (hpos f hf i).ne')
    exact
      (continuousOn_const : ContinuousOn
          (fun _ : EuclideanSpace ℝ (Fin n) ↦ max (d i) 0 + σ2) s).mul hlog
  have hsumArg :
      ContinuousOn (fun f : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, argTerm i f) s := by
    exact continuousOn_finsetSum Finset.univ (fun i _ ↦ hargCont i)
  have hsumLog :
      ContinuousOn (fun f : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, logTerm i f) s := by
    exact continuousOn_finsetSum Finset.univ (fun i _ ↦ hlogCont i)
  have hpen :
      ContinuousOn (fun f : EuclideanSpace ℝ (Fin n) ↦ (α / 2) * ‖f‖ ^ 2) s := by
    exact (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hObjectiveEq :
      coordinateShiftedObjective n K d σ2 α =
        (fun f : EuclideanSpace ℝ (Fin n) ↦
          (∑ i : Fin n, argTerm i f) - ∑ i : Fin n, logTerm i f +
            (α / 2) * ‖f‖ ^ 2) := by
    funext f
    rw [coordinateShiftedObjective_apply]
  rw [hObjectiveEq]
  exact (hsumArg.sub hsumLog).add hpen

/-- At positive regularization weight, the coordinate-shifted Poisson objective is
strictly convex on the nonnegative orthant if every feasible shifted prediction is positive. -/
lemma strictConvexOn_coordinateShiftedObjective_nonnegative
    (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ)
    (hα : 0 < α)
    (hpos :
      ∀ f : EuclideanSpace ℝ (Fin n),
        f ∈ dual_problem_feasible_set n →
          ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    StrictConvexOn ℝ (dual_problem_feasible_set n)
      (coordinateShiftedObjective n K d σ2 α) := by
  let s : Set (EuclideanSpace ℝ (Fin n)) := dual_problem_feasible_set n
  let a : Fin n → ℝ := fun i ↦ max (d i) 0 + σ2
  let coordTerm : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i f ↦
      (Matrix.toEuclideanLin K f i + σ2) -
        a i * Real.log (Matrix.toEuclideanLin K f i + σ2)
  let penalty : EuclideanSpace ℝ (Fin n) → ℝ := fun f ↦ (α / 2) * ‖f‖ ^ 2
  have hsConvex : Convex ℝ s :=
    (NonnegativeOrthant.closedConvex_feasibleSet n).convex
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ s := by
    simp [s, mem_dual_problem_feasible_set]
  have hcoordConvex : ∀ i : Fin n, ConvexOn ℝ s (coordTerm i) := by
    intro i
    refine ⟨hsConvex, ?_⟩
    intro x hx y hy β γ hβ hγ hβγ
    have hxpos : 0 < Matrix.toEuclideanLin K x i + σ2 := hpos x hx i
    have hypos : 0 < Matrix.toEuclideanLin K y i + σ2 := hpos y hy i
    have hai : 0 ≤ a i := by
      dsimp [a]
      have hσ2 : 0 < σ2 := by
        simpa using (hpos 0 h0_mem i)
      exact add_nonneg (le_max_right _ _) hσ2.le
    have hcoord :=
      (PoissonLikelihood.convexOn_coordinateObjective (a := a i) hai).2
        hxpos hypos hβ hγ hβγ
    have hcombo :
        (K *ᵥ (β • x.ofLp + γ • y.ofLp)) i + σ2 =
          β * ((K *ᵥ x.ofLp) i + σ2) +
            γ * ((K *ᵥ y.ofLp) i + σ2) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      calc
        (β • (K *ᵥ x.ofLp) + γ • (K *ᵥ y.ofLp)) i + σ2
            = β * (K *ᵥ x.ofLp) i + γ * (K *ᵥ y.ofLp) i + σ2 := by
                simp [smul_eq_mul, add_assoc]
        _ = β * (K *ᵥ x.ofLp) i + γ * (K *ᵥ y.ofLp) i + (β + γ) * σ2 := by
              rw [hβγ, one_mul]
        _ =
            β * ((K *ᵥ x.ofLp) i + σ2) +
              γ * ((K *ᵥ y.ofLp) i + σ2) := by
                ring
    simpa [coordTerm, hcombo, Matrix.toEuclideanLin, smul_eq_mul]
      using hcoord
  have hDataConvex :
      ConvexOn ℝ s (fun f : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, coordTerm i f) := by
    refine ⟨hsConvex, ?_⟩
    intro x hx y hy β γ hβ hγ hβγ
    simpa [Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul, mul_add, add_mul,
      add_assoc, add_left_comm, add_comm]
      using Finset.sum_le_sum fun i _ ↦ (hcoordConvex i).2 hx hy hβ hγ hβγ
  have hPenaltyEq :
      penalty =
        quadraticObjective (α • (1 : Matrix (Fin n) (Fin n) ℝ))
          (0 : EuclideanSpace ℝ (Fin n)) 0 := by
    funext f
    simp only [quadraticObjective, Matrix.quadraticAffine_apply]
    have hmat :
        Matrix.toEuclideanLin (α • (1 : Matrix (Fin n) (Fin n) ℝ)) f = α • f := by
      simp [Matrix.toEuclideanLin]
    rw [hmat, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp [penalty]
    ring
  have hPenaltyMatrix :
      (α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    simpa using
      (Matrix.PosDef.smul (x := (1 : Matrix (Fin n) (Fin n) ℝ))
        Matrix.PosDef.one hα)
  have hPenaltyStrictUniv : StrictConvexOn ℝ Set.univ penalty := by
    rw [hPenaltyEq]
    exact
      Matrix.strictConvexOn_quadraticObjective_of_posDef
        (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (0 : EuclideanSpace ℝ (Fin n)) 0 hPenaltyMatrix
  have hPenaltyStrict : StrictConvexOn ℝ s penalty :=
    hPenaltyStrictUniv.subset (by intro f hf; simp) hsConvex
  have hObjectiveEq :
      coordinateShiftedObjective n K d σ2 α =
        (fun f : EuclideanSpace ℝ (Fin n) ↦
          (∑ i : Fin n, coordTerm i f) + penalty f) := by
    funext f
    rw [coordinateShiftedObjective_apply]
    simp only [coordTerm, penalty, a, Finset.sum_sub_distrib]
  rw [hObjectiveEq]
  exact hDataConvex.add_strictConvexOn hPenaltyStrict

/-- If every feasible shifted prediction is positive, then the coordinate-shifted
Poisson objective on the nonnegative orthant is bounded below by the sum of the scalar
minima at the shifted clipped data, plus the quadratic penalty. -/
lemma coordinateShiftedObjective_lowerBound_nonnegative
    (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ)
    (hpos :
      ∀ f : EuclideanSpace ℝ (Fin n),
        f ∈ dual_problem_feasible_set n →
          ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    ∀ f : EuclideanSpace ℝ (Fin n),
      f ∈ dual_problem_feasible_set n →
        (∑ i : Fin n,
          ((max (d i) 0 + σ2) - (max (d i) 0 + σ2) * Real.log (max (d i) 0 + σ2))) +
          (α / 2) * ‖f‖ ^ 2 ≤
          coordinateShiftedObjective n K d σ2 α f := by
  let s : Set (EuclideanSpace ℝ (Fin n)) := dual_problem_feasible_set n
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ s := by
    simp [s, mem_dual_problem_feasible_set]
  intro f hf
  have hcoord :
      ∀ i : Fin n,
        ((max (d i) 0 + σ2) - (max (d i) 0 + σ2) * Real.log (max (d i) 0 + σ2)) ≤
          (Matrix.toEuclideanLin K f i + σ2) -
            (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2) := by
    intro i
    have hai : 0 < max (d i) 0 + σ2 := by
      have hσ2 : 0 < σ2 := by
        simpa using (hpos 0 h0_mem i)
      exact add_pos_of_nonneg_of_pos (le_max_right _ _) hσ2
    exact PoissonLikelihood.coordinateObjective_le_of_pos hai (hpos f hf i)
  have hsum :
      (∑ i : Fin n,
        ((max (d i) 0 + σ2) - (max (d i) 0 + σ2) * Real.log (max (d i) 0 + σ2))) ≤
        ∑ i : Fin n,
          ((Matrix.toEuclideanLin K f i + σ2) -
            (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2)) := by
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hpen :
      (∑ i : Fin n,
        ((max (d i) 0 + σ2) - (max (d i) 0 + σ2) * Real.log (max (d i) 0 + σ2))) +
          (α / 2) * ‖f‖ ^ 2 ≤
        (∑ i : Fin n,
          ((Matrix.toEuclideanLin K f i + σ2) -
            (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2))) +
          (α / 2) * ‖f‖ ^ 2 := by
    simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hsum ((α / 2) * ‖f‖ ^ 2)
  rw [coordinateShiftedObjective_apply]
  simpa only [Finset.sum_sub_distrib] using hpen

/-- The coordinate-shifted Poisson objective attains its minimum at a unique point
of the nonnegative orthant when the regularization weight is positive and every
feasible shifted prediction is positive. -/
theorem existsUnique_isMinOn_coordinateShiftedObjective_nonnegative
    (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ)
    (hα : 0 < α)
    (hpos :
      ∀ f : EuclideanSpace ℝ (Fin n),
        f ∈ dual_problem_feasible_set n →
          ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    ∃! f : EuclideanSpace ℝ (Fin n),
      f ∈ dual_problem_feasible_set n ∧
        IsMinOn (coordinateShiftedObjective n K d σ2 α)
          (dual_problem_feasible_set n) f := by
  let J : EuclideanSpace ℝ (Fin n) → ℝ := coordinateShiftedObjective n K d σ2 α
  let s : Set (EuclideanSpace ℝ (Fin n)) := dual_problem_feasible_set n
  let a : Fin n → ℝ := fun i ↦ max (d i) 0 + σ2
  let L : ℝ := ∑ i : Fin n, (a i - a i * Real.log (a i))
  have hJ_cont : ContinuousOn J s :=
    continuousOn_coordinateShiftedObjective n K d σ2 α s hpos
  have hJ_strict : StrictConvexOn ℝ s J :=
    strictConvexOn_coordinateShiftedObjective_nonnegative n K d σ2 α hα hpos
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ s := by
    simp [s, mem_dual_problem_feasible_set]
  have hLower :
      ∀ f : EuclideanSpace ℝ (Fin n),
        f ∈ s → L + (α / 2) * ‖f‖ ^ 2 ≤ J f := by
    simpa [J, s, a, L] using
      (coordinateShiftedObjective_lowerBound_nonnegative n K d σ2 α hpos)
  let B : ℝ := |J 0 - L| + 1
  let R : ℝ := max 1 (2 * B / α + 1)
  have hR_pos : 0 < R := by
    dsimp [R]
    linarith [le_max_left (1 : ℝ) (2 * B / α + 1)]
  have h0_ball : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 R := by
    simp [Metric.mem_closedBall, hR_pos.le]
  have hCompact : IsCompact (s ∩ Metric.closedBall 0 R) := by
    have hClosed : IsClosed (s ∩ Metric.closedBall 0 R) :=
      (NonnegativeOrthant.closedConvex_feasibleSet n).isClosed.inter Metric.isClosed_closedBall
    exact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
        hClosed (by intro f hf; exact hf.2)
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ :=
    hCompact.exists_isMinOn ⟨0, ⟨h0_mem, h0_ball⟩⟩
      (hJ_cont.mono (by intro f hf; exact hf.1))
  have hfStar_feasible : fStar ∈ s := hfStar_mem.1
  have hfStar_le_zero : J fStar ≤ J 0 := hfStar_min ⟨h0_mem, h0_ball⟩
  have hGlobalMin : IsMinOn J s fStar := by
    intro f hf
    by_cases hfBall : f ∈ Metric.closedBall 0 R
    · exact hfStar_min ⟨hf, hfBall⟩
    · have hR_lt_norm : R < ‖f‖ := by
        have hfBall' : ¬ ‖f‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hfBall
        exact lt_of_not_ge hfBall'
      have hBig : 2 * B / α < ‖f‖ := by
        have hAux : 2 * B / α + 1 ≤ R := le_max_right (1 : ℝ) (2 * B / α + 1)
        linarith
      have hNorm_gt_one : 1 < ‖f‖ := by
        have hOne : 1 ≤ R := le_max_left (1 : ℝ) (2 * B / α + 1)
        linarith
      have hNorm_sq : ‖f‖ < ‖f‖ ^ 2 := by
        nlinarith
      have hPenaltyBig : B < (α / 2) * ‖f‖ ^ 2 := by
        have hBigSq : 2 * B / α < ‖f‖ ^ 2 := lt_trans hBig hNorm_sq
        have hBigMulSq : 2 * B < α * ‖f‖ ^ 2 := by
          have htmp : 2 * B < ‖f‖ ^ 2 * α := (div_lt_iff₀ hα).mp hBigSq
          simpa [mul_comm] using htmp
        nlinarith [hBigMulSq]
      have hZero_lt_B : J 0 < L + B := by
        dsimp [B]
        linarith [le_abs_self (J 0 - L)]
      have hLB_lt_Jf : L + B < J f := by
        have hLB_lt_pen : L + B < L + (α / 2) * ‖f‖ ^ 2 := by
          linarith
        exact lt_of_lt_of_le hLB_lt_pen (hLower f hf)
      have hZero_lt_Jf : J 0 < J f := lt_trans hZero_lt_B hLB_lt_Jf
      exact hfStar_le_zero.trans hZero_lt_Jf.le
  refine ⟨fStar, ⟨hfStar_feasible, hGlobalMin⟩, ?_⟩
  intro g hg
  exact hJ_strict.eq_of_isMinOn hg.2 hGlobalMin hg.1 hfStar_feasible

end PoissonInverse
