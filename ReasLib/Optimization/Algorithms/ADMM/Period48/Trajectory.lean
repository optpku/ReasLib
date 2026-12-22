/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Optimization.Algorithms.ADMM.Period48.Quadratic
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycleTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The period-48 consensus ADMM trajectory

A factor `S` with `Sᵀ S = gramMatrix` realizes the cyclic data in Euclidean
space. At or above the critical relaxation factor, the two extended indicators
give a consensus ADMM trajectory. The post-update state is injective as a
function of the phase, so its least positive period is 48. The squared residual
norm is a positive value of the Gram quadratic form, invariant under phase shifts.
-/

@[expose] public section

namespace ConsensusADMM.Period48.Realization

noncomputable section

/-- The post-update ADMM state of the realized period-48 data, indexed by its cyclic
phase. -/
def statePhase (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ) (i : ZMod 48) :
    EuclideanSpace ℝ (Fin 2 × Fin 48) × EuclideanSpace ℝ (Fin 2 × Fin 48) ×
      EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  (ProjectionCycle.xVertex γ (eta S) (nu S γ) i, eta S i, nu S γ i)

/-- For a Gram factor `S` with `Sᵀ S = H`, the post-update phase state is injective
for every multiplier, since its second component is the realized first-block family. -/
lemma statePhase_injective (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (γ : ℝ) :
    Function.Injective (statePhase S γ) := by
  intro i j hij
  refine eta_injective S factor ?_
  have hcomp := congrArg (fun s => s.2.1) hij
  simpa only [statePhase] using hcomp

/-- For every Gram factor `S` with `Sᵀ S = H` and every multiplier factor on the critical
half-line, the prescribed sequences form an indicator-objective consensus ADMM trajectory
of exact period `48`. -/
theorem trajectory_exactPeriod
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (γ : ℝ)
    (lowerBound : criticalFactor ≤ γ) :
    IsTrajectory γ (_root_.extendedIndicator (xSet S)) (_root_.extendedIndicator (ySet S))
        (ProjectionCycle.xSequence γ (eta S) (nu S γ))
        (ProjectionCycle.ySequence (eta S)) (ProjectionCycle.dualSequence (nu S γ)) ∧
      HasExactPeriod 48 (ProjectionCycle.xSequence γ (eta S) (nu S γ))
        (ProjectionCycle.ySequence (eta S)) (ProjectionCycle.dualSequence (nu S γ)) := by
  have hγ : 0 < γ := criticalFactor_pos.trans_le lowerBound
  have hcycle := isProjectionCycle S factor γ lowerBound
  have hsets := xSet_ySet_eq S γ lowerBound
  -- Identify every post-update state with the injective cyclic phase family.
  have hstate : ∀ k : ℕ,
      (ProjectionCycle.xSequence γ (eta S) (nu S γ) (k + 1),
        ProjectionCycle.ySequence (eta S) (k + 1),
        ProjectionCycle.dualSequence (nu S γ) (k + 1)) = statePhase S γ (k : ZMod 48) := by
    intro k
    simp only [ProjectionCycle.xSequence_succ, ProjectionCycle.ySequence_succ,
      ProjectionCycle.dualSequence_succ, statePhase]
  refine ⟨?_, ?_⟩
  · -- Transfer the generic trajectory across the hull identifications.
    simpa only [hsets.1, hsets.2] using
      IsProjectionCycle.isTrajectory γ (eta S) (nu S γ) (by norm_num) hγ hcycle
  · rw [ConsensusADMM.exactPeriod_iff]
    constructor
    · -- Adding `48` returns to the same residue class.
      intro k
      simp only [hstate (k + 48), hstate k, Nat.cast_add, ZMod.natCast_self, add_zero]
    · -- A positive period identifies two phases, so injectivity forces `48 ∣ n`.
      intro n hn hper
      have hper' : (ProjectionCycle.xSequence γ (eta S) (nu S γ) (n + 1),
            ProjectionCycle.ySequence (eta S) (n + 1),
            ProjectionCycle.dualSequence (nu S γ) (n + 1)) =
          (ProjectionCycle.xSequence γ (eta S) (nu S γ) (0 + 1),
            ProjectionCycle.ySequence (eta S) (0 + 1),
            ProjectionCycle.dualSequence (nu S γ) (0 + 1)) := by
        simpa using hper 0
      rw [hstate n] at hper'
      rw [hstate 0] at hper'
      have hp : statePhase S γ (n : ZMod 48) = statePhase S γ (0 : ZMod 48) := hper'
      have hzero : (n : ZMod 48) = 0 := statePhase_injective S factor γ hp
      exact Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n 48).mp hzero)

/-- For every Gram factor `S` with `Sᵀ S = H` and every multiplier factor on the critical
half-line, the realized residual norms are all equal to one positive constant. -/
theorem constantPositiveResidual
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (γ : ℝ)
    (lowerBound : criticalFactor ≤ γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ‖ProjectionCycle.residual γ (nu S γ) i‖ = c := by
  have hγ : γ ≠ 0 := (criticalFactor_pos.trans_le lowerBound).ne'
  -- The squared residual norm is the phase-invariant quadratic form of `ρ`.
  have hsq : ∀ i : ZMod 48, ‖ProjectionCycle.residual γ (nu S γ) i‖ ^ 2 =
      coefficientQuadratic (Coefficient.rho 0) := by
    intro i
    rw [Realization.residual_eq S γ hγ i, Realization.rho_mulVec,
      norm_sq_toLp_mulVec S factor, coefficientQuadratic_rho_eq i]
  refine ⟨‖ProjectionCycle.residual γ (nu S γ) 0‖, ?_, fun i => ?_⟩
  · -- The common value is nonzero because the phase-zero residual is nonzero.
    have hpos : 0 < coefficientQuadratic (Coefficient.rho 0) :=
      coefficientQuadratic_pos Coefficient.rho_zero_ne_zero
    have hne : ‖ProjectionCycle.residual γ (nu S γ) 0‖ ≠ 0 := by
      intro hzero
      have h0 := hsq 0
      rw [hzero, pow_two, zero_mul] at h0
      linarith
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  · -- Equal squared norms and nonnegativity give equal norms.
    have hsquare : ‖ProjectionCycle.residual γ (nu S γ) i‖ ^ 2 =
        ‖ProjectionCycle.residual γ (nu S γ) 0‖ ^ 2 := by
      rw [hsq i, hsq 0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with heq | heq
    · exact heq
    · nlinarith [norm_nonneg (ProjectionCycle.residual γ (nu S γ) i),
        norm_nonneg (ProjectionCycle.residual γ (nu S γ) 0)]

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

/-- For any factor `S` with `S.transpose * S = gramMatrix`, the period-48 realization at the
critical relaxation factor satisfies the strictification hypotheses: the factor lies in `(0, 2)`,
the realized families form a projection cycle, a phase residual is nonzero, and the second block
has strict supports. -/
theorem strictificationHypotheses
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) :
    0 < criticalFactor ∧ criticalFactor < 2 ∧
      IsProjectionCycle criticalFactor (eta S) (nu S criticalFactor) ∧
      (∃ i, ProjectionCycle.residual criticalFactor (nu S criticalFactor) i ≠ 0) ∧
      HasStrictBlock criticalFactor (eta S) (nu S criticalFactor) := by
  have hcycle := isProjectionCycle S factor criticalFactor le_rfl
  obtain ⟨c, hc, hres⟩ := constantPositiveResidual S factor criticalFactor le_rfl
  have hn : ∃ i, ProjectionCycle.residual criticalFactor (nu S criticalFactor) i ≠ 0 := by
    refine ⟨0, ?_⟩
    intro hz
    have hh := hres 0
    rw [hz, norm_zero] at hh
    linarith
  refine ⟨criticalFactor_pos, by rw [criticalFactor_eq]; norm_num, hcycle, hn, ?_⟩
  rw [hasStrictBlock_iff]
  exact Or.inr (ProjectionCycle.strictNonselfSupports_iff.mpr (secondSupports_strict S factor))

end ConsensusADMM.Period48.Realization
