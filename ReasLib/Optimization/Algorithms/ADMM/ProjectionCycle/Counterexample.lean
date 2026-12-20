/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ConsensusCoordinates
public import ReasLib.Optimization.Algorithms.ADMM.UniformConvergence
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycleTrajectory
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle.Strictification
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle.Stability
import Mathlib.Analysis.Convex.Topology

/-!
# Projection cycles as ADMM counterexamples

A Euclidean projection cycle with at least two phases and a nonzero phase
residual gives a consensus ADMM trajectory whose residual does not tend to
zero. The two convex hulls defining the projections give indicator objectives,
and the origin gives a KKT point for the consensus problem.

For relaxation in `(0, 2)`, a cycle with one strict block can be made strict
in both blocks and continued to a smaller relaxation. This places the original
relaxation strictly above the uniform convergence endpoint. With orthogonal
cyclic symmetry, strict supports and a positive squared residual at phase zero
suffice for the same bound, including in the scaled multiplier coordinates.
-/

public section

open Filter

namespace ConsensusADMM.IsProjectionCycle

/-- At positive relaxation `γ`, a Euclidean projection cycle with at least two
phases and a nonzero phase residual refutes uniform ADMM convergence at `γ`.
The associated consensus problem uses the constraint matrices `I` and `-I`. -/
theorem not_uniformConvergenceAt {N d : ℕ}
    (γ : ℝ) (η ν : ZMod N → EuclideanSpace ℝ (Fin d))
    (hN : 2 ≤ N) (hγ : 0 < γ) (hcycle : IsProjectionCycle γ η ν)
    (hnonzero : ∃ i, ProjectionCycle.residual γ ν i ≠ 0) :
    ¬ ADMM.UniformConvergenceAt γ := by
  have hN0 : NeZero N := ⟨by omega⟩
  have hfinite : Finite (ZMod N) := @Finite.of_fintype _ (@ZMod.fintype N hN0)
  let X := ProjectionCycle.xSet γ η ν
  let Y := ProjectionCycle.ySet η
  have hX0 : 0 ∈ X := by
    rw [show X = _ from ProjectionCycle.xSet_def γ η ν]
    exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
  have hY0 : 0 ∈ Y := by
    rw [show Y = _ from ProjectionCycle.ySet_def η]
    exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
  have hXC : IsClosed X := by
    rw [show X = _ from ProjectionCycle.xSet_def γ η ν]
    exact ((@Set.finite_range _ _ (ProjectionCycle.xVertex γ η ν) hfinite).insert 0)
      |>.isClosed_convexHull ℝ
  have hYC : IsClosed Y := by
    rw [show Y = _ from ProjectionCycle.ySet_def η]
    exact ((@Set.finite_range _ _ η hfinite).insert 0).isClosed_convexHull ℝ
  have hf := ADMM.IsClosedProperConvex.consensusIndicator hXC
    (by rw [show X = _ from ProjectionCycle.xSet_def γ η ν]; exact convex_convexHull ℝ _) hX0
  have hg := ADMM.IsClosedProperConvex.consensusIndicator hYC
    (by rw [show Y = _ from ProjectionCycle.ySet_def η]; exact convex_convexHull ℝ _) hY0
  have hfbot (z) : extendedIndicator X z ≠ ⊥ := by
    simpa only [WithLp.toLp_ofLp] using hf.ne_bot z.ofLp
  have hgbot (z) : extendedIndicator Y z ≠ ⊥ := by
    simpa only [WithLp.toLp_ofLp] using hg.ne_bot z.ofLp
  have hz := isTrajectory γ η ν hN hγ hcycle
  let z := ADMM.Trajectory.ofConsensus hfbot hgbot hz
  intro uniform
  have hconv := (ADMM.uniformConvergenceAt_iff.mp uniform d d d (ADMM.Problem.ofConsensus (extendedIndicator X)
    (extendedIndicator Y)) hf hg ⟨0, 0, 0, ADMM.Problem.ofConsensus_indicator_isKKT hX0 hY0⟩
    1 zero_lt_one z).1
  have hpost := (ADMM.Trajectory.converges_iff.mp hconv).1.comp (tendsto_add_atTop_nat 1)
  have hEuclidean := ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto 0).comp hpost
  apply residual_not_tendsto γ η ν hN hγ hcycle hnonzero
  have heq : ProjectionCycle.primalResidual γ η ν =
      WithLp.toLp 2 ∘ z.primalResidual ∘ (fun k : ℕ ↦ k + 1) := by
    funext k
    exact (ADMM.Trajectory.ofConsensus_primalResidual hfbot hgbot hz (k + 1)).symm
  rw [heq]
  simpa only [WithLp.toLp_zero] using hEuclidean

open ConsensusADMM ProjectionCycle

universe u

variable {N : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With at least two phases and `0 < γ < 2`, a projection cycle with a nonzero
phase residual and at least one strict block forces `γ` to lie strictly above the
uniform ADMM convergence endpoint. -/
theorem uniformConvergenceEndpoint_lt (γ : ℝ) (η ν : ZMod N → E) (hN : 2 ≤ N)
    (hγ : 0 < γ) (hγtwo : γ < 2) (hcycle : ConsensusADMM.IsProjectionCycle γ η ν)
    (hnonzero : ∃ i, residual γ ν i ≠ 0) (hstrict : HasStrictBlock γ η ν) :
    ADMM.uniformConvergenceEndpoint < γ := by
  classical
  have hN0 : NeZero N := ⟨by omega⟩
  obtain ⟨d, _, η', ν', hstrict', hnonzero', _⟩ :=
    strictifyOneBlock γ η ν hN hγ hγtwo hcycle hnonzero hstrict
  obtain ⟨t, htpos, htγ, htstrict, htnonzero⟩ :=
    @ConsensusADMM.IsStrictProjectionCycle.exists_smaller_relaxation N _ _ _ _ _ _ hN0
      hγ hstrict' hnonzero'
  have hfail := not_uniformConvergenceAt t η' ν' hN htpos
    htstrict.isProjectionCycle htnonzero
  have hbound : ADMM.uniformConvergenceEndpoint ≤ t := by
    rw [ADMM.uniformConvergenceEndpoint_def]
    let S := {c : ℝ | 0 < c ∧ ∀ s, 0 < s → s < c → ADMM.UniformConvergenceAt s}
    change sSup S ≤ t
    by_cases hS : S.Nonempty
    · apply csSup_le hS
      intro c hc
      by_contra hct
      exact hfail (hc.2 t htpos (lt_of_not_ge hct))
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
      exact htpos.le
  exact hbound.trans_lt htγ

end ConsensusADMM.IsProjectionCycle

namespace ConsensusADMM

/-- With at least two phases and `0 < γ < 2`, common orthogonal cyclic symmetry,
strict phase-zero supports for both blocks, and a positive squared residual
norm at phase zero force `γ` above the uniform ADMM convergence endpoint.
The bound applies regardless of the minimal period. -/
theorem endpoint_lt_of_zeroPhase
    {N : ℕ} [NeZero N] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (η ν : ZMod N → E)
    (hN : 2 ≤ N) (hγ : 0 < γ) (hγtwo : γ < 2)
    (symmetry : ProjectionCycle.HasOrthogonalCyclicSymmetry η ν)
    (hfirst : ZeroPhaseStrictSupports (ProjectionCycle.xVertex γ η ν)
      (ProjectionCycle.firstNormal γ η ν))
    (hsecond : ZeroPhaseStrictSupports η (ProjectionCycle.secondNormal γ ν))
    (hresidual : 0 < ‖ProjectionCycle.residual γ ν 0‖ ^ 2) :
    ADMM.uniformConvergenceEndpoint < γ := by
  have hcycle := ProjectionCycle.isStrictProjectionCycle_of_supportsAtZero γ η ν symmetry hfirst hsecond
  have hnonzero : ∃ i, ProjectionCycle.residual γ ν i ≠ 0 := by
    refine ⟨0, ?_⟩
    intro hzero
    simp [hzero] at hresidual
  exact IsProjectionCycle.uniformConvergenceEndpoint_lt γ η ν hN hγ hγtwo
    hcycle.isProjectionCycle hnonzero (hasStrictBlock_iff.mpr
      (Or.inl (isStrictProjectionCycle_iff.mp hcycle).1))

end ConsensusADMM

namespace ConsensusADMM.RefinedEndpoint

universe u

variable {N : ℕ} {E : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a cycle of at least two phases with relaxation factor `0 < γ < 2`,
common orthogonal cyclic symmetry, strict phase-zero supports for both blocks,
and a positive squared multiplier displacement at phase zero force `γ`
above the uniform ADMM convergence endpoint. -/
theorem endpoint_lt_of_scaled_zeroPhase [NeZero N] (γ : ℝ) (η w : ZMod N → E)
    (hN : 2 ≤ N) (hγ : 0 < γ) (hγtwo : γ < 2)
    (symmetry : ProjectionCycle.HasOrthogonalCyclicSymmetry η w)
    (hfirst : ZeroPhaseStrictSupports (imageVertex η w) (firstSupportNormal γ η w))
    (hsecond : ZeroPhaseStrictSupports η (secondSupportNormal γ w))
    (hresidual : 0 < ‖displacement w 0‖ ^ 2) :
    ADMM.uniformConvergenceEndpoint < γ := by
  apply ConsensusADMM.endpoint_lt_of_zeroPhase γ η (fun k ↦ γ • w k) hN hγ hγtwo
    (ProjectionCycle.HasOrthogonalCyclicSymmetry.smul_right γ η w symmetry)
  · simpa only [ZeroPhaseStrictSupports, ProjectionCycle.xVertex_scaled γ hγ.ne',
      ProjectionCycle.firstNormal_scaled γ hγ.ne'] using hfirst
  · simpa only [ZeroPhaseStrictSupports, ProjectionCycle.secondNormal_scaled γ hγ.ne'] using hsecond
  · simpa only [ProjectionCycle.residual_scaled γ hγ.ne'] using hresidual

end ConsensusADMM.RefinedEndpoint
