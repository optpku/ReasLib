/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ADMM.ConsensusCoordinates
public import ReasLib.Optimization.Algorithms.ADMM.Trajectory
public import ReasLib.Optimization.Algorithms.ADMM.ConsensusTrajectory

/-!
# Coordinate transport for consensus ADMM trajectories

A unit-penalty consensus trajectory on Euclidean space can be expressed
as a trajectory of the matrix-form ADMM problem. If both objectives avoid
`⊥`, the transport preserves the finite block minima and the relaxed
multiplier update. The coordinate primal residual represents the
Euclidean difference between the two primal iterates.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ADMM.Trajectory

variable {d : ℕ}

/-- Coordinate transport of a unit-penalty Euclidean consensus trajectory
preserves both finite block minima and the multiplier recurrence. The objectives
never take `⊥` and may take `⊤` away from the attained minima. -/
noncomputable def ofConsensus {γ : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → EReal}
    {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥)
    (hz : ConsensusADMM.IsTrajectory γ f g x y v) :
    Trajectory (Problem.ofConsensus f g) 1 γ := by
  refine ofSequences (fun k ↦ (x k).ofLp) (fun k ↦ (y k).ofLp)
    (fun k ↦ (v k).ofLp) ?_ ?_ ?_
  · intro k
    refine ⟨(f (x (k + 1))).toReal + inner ℝ (v k) (x (k + 1) - y k) +
      ‖x (k + 1) - y k‖ ^ 2 / 2, ?_, ?_⟩
    · simp only [Problem.ofConsensus_firstBlockObjective, EReal.coe_add,
        EReal.coe_toReal (hz k).2.2.1 (hf _), add_assoc]
    · intro z
      calc
        _ = f (x (k + 1)) +
            ((inner ℝ (v k) (x (k + 1) - y k) + ‖x (k + 1) - y k‖ ^ 2 / 2 : ℝ) : EReal) :=
          Problem.ofConsensus_firstBlockObjective f g _ _ _
        _ ≤ f (WithLp.toLp 2 z) +
            ((inner ℝ (v k) (WithLp.toLp 2 z - y k) +
              ‖WithLp.toLp 2 z - y k‖ ^ 2 / 2 : ℝ) : EReal) := (hz k).1 _
        _ = _ := by
          simpa only [WithLp.ofLp_toLp] using
            (Problem.ofConsensus_firstBlockObjective f g (v k) (y k) (WithLp.toLp 2 z)).symm
  · intro k
    refine ⟨(g (y (k + 1))).toReal + inner ℝ (v k) (x (k + 1) - y (k + 1)) +
      ‖x (k + 1) - y (k + 1)‖ ^ 2 / 2, ?_, ?_⟩
    · simp only [Problem.ofConsensus_secondBlockObjective, EReal.coe_add,
        EReal.coe_toReal (hz k).2.2.2.1 (hg _), add_assoc]
    · intro z
      calc
        _ = g (y (k + 1)) +
            ((inner ℝ (v k) (x (k + 1) - y (k + 1)) +
              ‖x (k + 1) - y (k + 1)‖ ^ 2 / 2 : ℝ) : EReal) :=
          Problem.ofConsensus_secondBlockObjective f g _ _ _
        _ ≤ g (WithLp.toLp 2 z) +
            ((inner ℝ (v k) (x (k + 1) - WithLp.toLp 2 z) +
              ‖x (k + 1) - WithLp.toLp 2 z‖ ^ 2 / 2 : ℝ) : EReal) := (hz k).2.1 _
        _ = _ := by
          simpa only [WithLp.ofLp_toLp] using
            (Problem.ofConsensus_secondBlockObjective f g (v k) (x (k + 1)) (WithLp.toLp 2 z)).symm
  · intro k
    have h := congrArg WithLp.ofLp (hz k).2.2.2.2
    simpa [Problem.ofConsensus, Problem.ofData, Matrix.neg_mulVec, sub_eq_add_neg] using h

/-- At every time `k`, re-embedding the primal residual of a transported
unit-penalty consensus trajectory gives the Euclidean difference `x k - y k`. -/
lemma ofConsensus_primalResidual {γ : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → EReal}
    {x y v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥)
    (hz : ConsensusADMM.IsTrajectory γ f g x y v) (k : ℕ) :
    WithLp.toLp 2 ((ofConsensus hf hg hz).primalResidual k) = x k - y k := by
  simp only [primalResidual_apply, ofConsensus, ofSequences, Problem.ofConsensus, Problem.ofData,
    Matrix.one_mulVec, Matrix.neg_mulVec, sub_zero, ← sub_eq_add_neg, ← WithLp.ofLp_sub,
    WithLp.toLp_ofLp]

end ADMM.Trajectory
