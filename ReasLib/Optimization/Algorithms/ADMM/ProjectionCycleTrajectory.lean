/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle
public import ReasLib.Optimization.Algorithms.ADMM.ConsensusTrajectory
public import ReasLib.Optimization.Problems.ADMM.ConsensusOptimality
import ReasLib.Optimization.Proximal.IndicatorQuadratic
import Mathlib.Tactic.Abel

/-!
# Consensus ADMM trajectories from projection cycles

The phasewise support inequalities extend to the convex hull of each
block's vertices and the origin. They certify the two unique block
minimizers for the extended indicator objectives, realizing the cyclic
sequences as a unit-penalty consensus ADMM trajectory.

The origin is primal optimal with value zero and gives a zero-multiplier
KKT point. The least positive post-update period divides the number of
phases. A nonzero phase residual recurs infinitely often and prevents
the primal residual sequence from tending to zero.
-/

public section

open Filter
open scoped RealInnerProductSpace

namespace ConsensusADMM.IsProjectionCycle

open ConsensusADMM ProjectionCycle

universe u

variable {N : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonself-support certificate extends from the phase vertices and the origin
to their convex hull. -/
private lemma nonselfSupports_convexHull {p n : ZMod N → E}
    (supports : NonselfSupports p n) (i : ZMod N) (z : E)
    (hz : z ∈ convexHull ℝ (Set.insert 0 (Set.range p))) :
    0 ≤ inner ℝ (n i) (p i - z) := by
  -- Express the supporting half-space in a form whose convexity is immediate
  -- from linearity in the comparison point.
  let H : Set E := {w | inner ℝ (n i) w ≤ inner ℝ (n i) (p i)}
  have generators_mem : Set.insert 0 (Set.range p) ⊆ H := by
    intro w hw
    rcases hw with rfl | ⟨j, rfl⟩
    · have origin_support := (nonselfSupports_iff.mp supports i).1
      simpa only [H, Set.mem_ofPred_eq, inner_zero_right, sub_zero,
        inner_sub_right, sub_nonneg] using origin_support
    · by_cases hji : j = i
      · subst j
        simp only [H, Set.mem_ofPred_eq, le_refl]
      · have vertex_support := (nonselfSupports_iff.mp supports i).2 j hji
        simpa only [H, Set.mem_ofPred_eq, inner_sub_right, sub_nonneg] using vertex_support
  have convex_H : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hx hy ⊢
    calc
      a * inner ℝ (n i) x + b * inner ℝ (n i) y ≤
          a * inner ℝ (n i) (p i) + b * inner ℝ (n i) (p i) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = inner ℝ (n i) (p i) := by rw [← add_mul, hab, one_mul]
  -- Minimality of the convex hull now places every feasible comparison point
  -- in the same supporting half-space.
  have hzH : z ∈ H := convexHull_min generators_mem convex_H hz
  simpa only [H, Set.mem_ofPred_eq, inner_sub_right, sub_nonneg] using hzH

/-- The two supported projection steps simultaneously give the prescribed
trajectory and uniqueness of both block updates. -/
private lemma blockUpdates (γ : ℝ) (η ν : ZMod N → E) (hγ : 0 < γ)
    (hcycle : ConsensusADMM.IsProjectionCycle γ η ν) :
    IsTrajectory γ (_root_.extendedIndicator (xSet γ η ν)) (_root_.extendedIndicator (ySet η))
        (xSequence γ η ν) (ySequence η) (dualSequence ν) ∧
      HasUniqueUpdates (_root_.extendedIndicator (xSet γ η ν)) (_root_.extendedIndicator (ySet η))
        (xSequence γ η ν) (ySequence η) (dualSequence ν) := by
  obtain ⟨first_supports, second_supports⟩ := isProjectionCycle_iff.mp hcycle
  -- Each phase vertex belongs to its corresponding convex hull.
  have firstVertex_mem (i : ZMod N) : xVertex γ η ν i ∈ xSet γ η ν := by
    rw [xSet_def]
    exact (subset_convexHull ℝ (Set.insert 0 (Set.range (xVertex γ η ν))))
      (Or.inr ⟨i, rfl⟩)
  have secondVertex_mem (i : ZMod N) : η i ∈ ySet η := by
    rw [ySet_def]
    exact (subset_convexHull ℝ (Set.insert 0 (Set.range η))) (Or.inr ⟨i, rfl⟩)
  -- Extend both finite support tables over the complete feasible hulls.
  have firstHull_support (i : ZMod N) (z : E) (hz : z ∈ xSet γ η ν) :
      0 ≤ inner ℝ (firstNormal γ η ν i) (xVertex γ η ν i - z) := by
    apply nonselfSupports_convexHull first_supports i z
    simpa only [xSet_def] using hz
  have secondHull_support (i : ZMod N) (z : E) (hz : z ∈ ySet η) :
      0 ≤ inner ℝ (secondNormal γ ν i) (η i - z) := by
    apply nonselfSupports_convexHull second_supports i z
    simpa only [ySet_def] using hz
  -- The first normal is exactly the negative gradient of the first quadratic
  -- at its prescribed phase vertex.
  have firstGradient_support (i : ZMod N) :
      ∀ z ∈ xSet γ η ν,
        0 ≤ inner ℝ (η (i - 1) - ν (i - 1) - xVertex γ η ν i)
          (xVertex γ η ν i - z) := by
    intro z hz
    simpa only [firstNormal_apply] using firstHull_support i z hz
  have firstUpdate (i : ZMod N) :=
    extendedIndicator_affineQuadratic_uniqueMinimizer (firstVertex_mem i)
      (firstGradient_support i)
  -- For the second block, reversing the displacement changes the affine term
  -- into the same generic quadratic form with multiplier `-ν (i - 1)`.
  have secondNormal_as_gradient (i : ZMod N) :
      xVertex γ η ν i - (-ν (i - 1)) - η i = secondNormal γ ν i := by
    rw [xVertex_apply, secondNormal_apply]
    abel
  have secondGradient_support (i : ZMod N) :
      ∀ z ∈ ySet η,
        0 ≤ inner ℝ (xVertex γ η ν i - (-ν (i - 1)) - η i) (η i - z) := by
    intro z hz
    rw [secondNormal_as_gradient i]
    exact secondHull_support i z hz
  have secondUpdate (i : ZMod N) :=
    extendedIndicator_affineQuadratic_uniqueMinimizer (secondVertex_mem i)
      (secondGradient_support i)
  have secondObjective (i : ZMod N) (z : E) :
      inner ℝ (-ν (i - 1)) (z - xVertex γ η ν i) +
          ‖z - xVertex γ η ν i‖ ^ 2 / 2 =
        inner ℝ (ν (i - 1)) (xVertex γ η ν i - z) +
          ‖xVertex γ η ν i - z‖ ^ 2 / 2 := by
    have reverse_displacement :
        z - xVertex γ η ν i = -(xVertex γ η ν i - z) := by
      abel
    rw [reverse_displacement, inner_neg_left, inner_neg_right, norm_neg, neg_neg]
  constructor
  · rw [trajectory_iff]
    intro k
    -- Normalize the stored sequences to their common phase and use the two
    -- unique-minimizer certificates for the block inequalities and finiteness.
    rw [xSequence_succ, ySequence_succ, ySequence_apply, dualSequence_succ,
      dualSequence_apply]
    refine ⟨(firstUpdate (k : ZMod N)).1, ?_,
      (firstUpdate (k : ZMod N)).2.2, (secondUpdate (k : ZMod N)).2.2, ?_⟩
    · intro z
      have update := (secondUpdate (k : ZMod N)).1 z
      rw [secondObjective (k : ZMod N) (η (k : ZMod N)),
        secondObjective (k : ZMod N) z] at update
      exact update
    · -- The residual definition turns the relaxed multiplier step into the
      -- neighboring phase difference.
      rw [xVertex_apply, add_sub_cancel_left, residual_apply, smul_smul]
      simp [hγ.ne']
  · rw [uniqueUpdates_iff]
    intro k
    -- The first uniqueness implication already has the generic orientation;
    -- reverse both second-block displacements before applying its certificate.
    rw [xSequence_succ, ySequence_succ, ySequence_apply, dualSequence_apply]
    refine ⟨(firstUpdate (k : ZMod N)).2.1, ?_⟩
    intro z objective_le
    apply (secondUpdate (k : ZMod N)).2.1 z
    rw [secondObjective (k : ZMod N) z,
      secondObjective (k : ZMod N) (η (k : ZMod N))]
    exact objective_le

/-- The prescribed cyclic sequences form a unit-penalty consensus ADMM trajectory
for the extended indicators of the two cycle polytopes. -/
theorem isTrajectory (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hcycle : ConsensusADMM.IsProjectionCycle γ η ν) :
    IsTrajectory γ (_root_.extendedIndicator (xSet γ η ν)) (_root_.extendedIndicator (ySet η))
      (xSequence γ η ν) (ySequence η) (dualSequence ν) := by
  -- The shared block-update interface contains the complete trajectory proof.
  exact (blockUpdates γ η ν hγ hcycle).1

/-- Every block minimum along the prescribed projection-cycle trajectory is unique. -/
theorem hasUniqueUpdates (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hcycle : ConsensusADMM.IsProjectionCycle γ η ν) :
    HasUniqueUpdates (_root_.extendedIndicator (xSet γ η ν)) (_root_.extendedIndicator (ySet η))
      (xSequence γ η ν) (ySequence η) (dualSequence ν) := by
  -- The same phasewise certificates also contain both uniqueness implications.
  exact (blockUpdates γ η ν hγ hcycle).2

/-- The origin triple satisfies the consensus KKT conditions for the two cycle polytopes. -/
theorem isKKT (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hcycle : ConsensusADMM.IsProjectionCycle γ η ν) :
    IsKKT (_root_.extendedIndicator (xSet γ η ν)) (_root_.extendedIndicator (ySet η)) 0 0 0 := by
  -- Both defining convex hulls contain their explicitly inserted origin.
  have zero_mem_X : 0 ∈ xSet γ η ν := by
    rw [xSet_def]
    exact (subset_convexHull ℝ (Set.insert 0 (Set.range (xVertex γ η ν))))
      (Set.mem_insert 0 (Set.range (xVertex γ η ν)))
  have zero_mem_Y : 0 ∈ ySet η := by
    rw [ySet_def]
    exact (subset_convexHull ℝ (Set.insert 0 (Set.range η)))
      (Set.mem_insert 0 (Set.range η))
  -- Project the KKT clause of the generic origin-indicator result.
  exact (indicator_origin_optimality zero_mem_X zero_mem_Y).1

/-- The origin is primal optimal for the two cycle polytopes and has objective value zero. -/
theorem isOptimalValueZero (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hcycle : ConsensusADMM.IsProjectionCycle γ η ν) :
    IsPrimalMinimizer (_root_.extendedIndicator (xSet γ η ν)) (_root_.extendedIndicator (ySet η)) 0 ∧
      _root_.extendedIndicator (xSet γ η ν) 0 + _root_.extendedIndicator (ySet η) 0 = 0 := by
  -- Both defining convex hulls contain their explicitly inserted origin.
  have zero_mem_X : 0 ∈ xSet γ η ν := by
    rw [xSet_def]
    exact (subset_convexHull ℝ (Set.insert 0 (Set.range (xVertex γ η ν))))
      (Set.mem_insert 0 (Set.range (xVertex γ η ν)))
  have zero_mem_Y : 0 ∈ ySet η := by
    rw [ySet_def]
    exact (subset_convexHull ℝ (Set.insert 0 (Set.range η)))
      (Set.mem_insert 0 (Set.range η))
  -- Project primal minimality and the value identity from the common result.
  exact (indicator_origin_optimality zero_mem_X zero_mem_Y).2

/-- A nonzero phase residual prevents the prescribed primal residuals from converging to zero. -/
theorem residual_not_tendsto (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hcycle : ConsensusADMM.IsProjectionCycle γ η ν)
    (hnonzero : ∃ i, residual γ ν i ≠ 0) :
    ¬ Tendsto (primalResidual γ η ν) atTop (nhds 0) := by
  obtain ⟨i, residual_ne⟩ := hnonzero
  have residual_norm_pos : 0 < ‖residual γ ν i‖ := norm_pos_iff.mpr residual_ne
  intro converges
  rw [Metric.tendsto_atTop] at converges
  obtain ⟨K, eventually_close⟩ := converges ‖residual γ ν i‖ residual_norm_pos
  have N_ne_zero : NeZero N := ⟨by omega⟩
  let returnTime := i.val + K * N
  have K_le_returnTime : K ≤ returnTime := by
    dsimp only [returnTime]
    have K_le_multiple : K ≤ K * N := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left K (show 1 ≤ N by omega)
    exact K_le_multiple.trans (Nat.le_add_left _ _)
  have return_phase : (returnTime : ZMod N) = i := by
    dsimp only [returnTime]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    exact @ZMod.natCast_zmod_val N N_ne_zero i
  -- At the return time the strict convergence estimate reads `‖r‖ < ‖r‖`.
  have impossible := eventually_close returnTime K_le_returnTime
  rw [primalResidual_apply, return_phase, dist_zero_right] at impossible
  exact (lt_irrefl ‖residual γ ν i‖) impossible

/-- The positive minimal period of the prescribed trajectory divides the number of phases. -/
theorem minimalPeriod_dvd (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N) (hγ : 0 < γ)
    (hcycle : ConsensusADMM.IsProjectionCycle γ η ν) :
    ∃ d : ℕ, 0 < d ∧ d ∣ N ∧
      HasExactPeriod d (xSequence γ η ν) (ySequence η) (dualSequence ν) := by
  -- Every post-update component depends only on the phase in `ZMod N`, hence
  -- the entire state repeats after `N` steps.
  have state_periodic :
      Function.Periodic
        (fun k ↦
          (xSequence γ η ν (k + 1), ySequence η (k + 1), dualSequence ν (k + 1))) N := by
    intro k
    simp only [xSequence_succ, ySequence_succ, dualSequence_succ, Nat.cast_add,
      ZMod.natCast_self, add_zero]
  -- Choose the least positive state period; the generic remainder argument
  -- proves that it divides the displayed `N`-period.
  have N_pos : 0 < N := by omega
  exact exists_exactPeriod_dvd_of_periodic N_pos state_periodic

end ConsensusADMM.IsProjectionCycle
