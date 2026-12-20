/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle
public import ReasLib.Optimization.Algorithms.ADMM.ConsensusTrajectory
public import ReasLib.Data.EReal.Function
import ReasLib.Optimization.Proximal.AffineQuadratic
import Mathlib.Tactic.Abel

/-!
# Consensus ADMM cycles from supporting planes

If two real-valued objectives admit the prescribed supporting planes along a
projection cycle, their extended-real lifts realize that cycle as a consensus
ADMM trajectory for positive relaxation. The affine support inequalities and
the quadratic penalties make each prescribed primal update the unique block
minimizer.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM

/-- Supporting planes for the two projection-cycle normal families give the
corresponding real-valued consensus ADMM trajectory and unique block updates. -/
lemma ofRealSupportedCycle_updates
    {N : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gamma : ℝ) (eta nu : ZMod N → E) (f g : E → ℝ)
    (gamma_pos : 0 < gamma)
    (first_supports : ∀ i z,
      f (ProjectionCycle.xVertex gamma eta nu i) +
          inner ℝ (ProjectionCycle.firstNormal gamma eta nu i)
            (z - ProjectionCycle.xVertex gamma eta nu i) ≤ f z)
    (second_supports : ∀ i z,
      g (eta i) + inner ℝ (ProjectionCycle.secondNormal gamma nu i) (z - eta i) ≤ g z) :
    IsTrajectory gamma (f.toEReal) (g.toEReal)
        (ProjectionCycle.xSequence gamma eta nu) (ProjectionCycle.ySequence eta)
        (ProjectionCycle.dualSequence nu) ∧
      HasUniqueUpdates (f.toEReal) (g.toEReal)
        (ProjectionCycle.xSequence gamma eta nu) (ProjectionCycle.ySequence eta)
        (ProjectionCycle.dualSequence nu) := by
  -- The first support normal is already in the orientation required by the
  -- generic real augmented-minimizer certificate.
  have first_gradient_support (i : ZMod N) : ∀ z,
      f (ProjectionCycle.xVertex gamma eta nu i) +
          inner ℝ (eta (i - 1) - nu (i - 1) -
            ProjectionCycle.xVertex gamma eta nu i)
            (z - ProjectionCycle.xVertex gamma eta nu i) ≤ f z := by
    intro z
    simpa only [ProjectionCycle.firstNormal_apply] using first_supports i z
  have first_update (i : ZMod N) := toEReal_affineQuadratic_uniqueMinimizer f
    (ProjectionCycle.xVertex gamma eta nu i) (eta (i - 1)) (nu (i - 1))
    (first_gradient_support i)
  -- Negating the multiplier puts the second support normal into the same
  -- generic orientation.
  have second_normal_as_gradient (i : ZMod N) :
      ProjectionCycle.xVertex gamma eta nu i - (-nu (i - 1)) - eta i =
        ProjectionCycle.secondNormal gamma nu i := by
    rw [ProjectionCycle.xVertex_apply, ProjectionCycle.secondNormal_apply]
    abel
  have second_gradient_support (i : ZMod N) : ∀ z,
      g (eta i) + inner ℝ
          (ProjectionCycle.xVertex gamma eta nu i - (-nu (i - 1)) - eta i)
          (z - eta i) ≤ g z := by
    intro z
    rw [second_normal_as_gradient i]
    exact second_supports i z
  have second_update (i : ZMod N) := toEReal_affineQuadratic_uniqueMinimizer g
    (eta i) (ProjectionCycle.xVertex gamma eta nu i) (-nu (i - 1))
    (second_gradient_support i)
  have second_objective (i : ZMod N) (z : E) :
      inner ℝ (-nu (i - 1)) (z - ProjectionCycle.xVertex gamma eta nu i) +
          ‖z - ProjectionCycle.xVertex gamma eta nu i‖ ^ 2 / 2 =
        inner ℝ (nu (i - 1)) (ProjectionCycle.xVertex gamma eta nu i - z) +
          ‖ProjectionCycle.xVertex gamma eta nu i - z‖ ^ 2 / 2 := by
    have reverse_displacement :
        z - ProjectionCycle.xVertex gamma eta nu i =
          -(ProjectionCycle.xVertex gamma eta nu i - z) := by
      abel
    rw [reverse_displacement, inner_neg_left, inner_neg_right, norm_neg, neg_neg]
  constructor
  · rw [trajectory_iff]
    intro k
    -- Normalize every stored sequence to phase `k` and apply the two phasewise
    -- augmented-minimizer certificates.
    rw [ProjectionCycle.xSequence_succ, ProjectionCycle.ySequence_succ,
      ProjectionCycle.ySequence_apply, ProjectionCycle.dualSequence_succ,
      ProjectionCycle.dualSequence_apply]
    refine ⟨(first_update (k : ZMod N)).1, ?_,
      (first_update (k : ZMod N)).2.2, (second_update (k : ZMod N)).2.2, ?_⟩
    · intro z
      have update := (second_update (k : ZMod N)).1 z
      rw [second_objective (k : ZMod N) (eta (k : ZMod N)),
        second_objective (k : ZMod N) z] at update
      exact update
    · rw [ProjectionCycle.xVertex_apply, add_sub_cancel_left,
        ProjectionCycle.residual_apply, smul_smul]
      simp [gamma_pos.ne']
  · rw [uniqueUpdates_iff]
    intro k
    -- The second uniqueness implication is transported through the same
    -- displacement-reversal identity.
    rw [ProjectionCycle.xSequence_succ, ProjectionCycle.ySequence_succ,
      ProjectionCycle.ySequence_apply, ProjectionCycle.dualSequence_apply]
    refine ⟨(first_update (k : ZMod N)).2.1, ?_⟩
    intro z objective_le
    apply (second_update (k : ZMod N)).2.1 z
    rw [second_objective (k : ZMod N) z,
      second_objective (k : ZMod N) (eta (k : ZMod N))]
    exact objective_le

end ConsensusADMM
