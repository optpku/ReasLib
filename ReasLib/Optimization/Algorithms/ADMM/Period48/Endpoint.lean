/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.Period48.Trajectory
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle.Counterexample
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Upper bound on the uniform ADMM convergence endpoint

At the critical relaxation factor, the period-48 Gram realization is a
projection cycle with nonzero feasibility residual and strict
second-block support. These properties allow the cycle to be
strictified.

The resulting counterexample bounds the positive initial intervals of
uniform ADMM convergence from above. Strictification yields a strict
upper bound on their supremum by the critical factor.
-/

public section

namespace ConsensusADMM.Period48.Realization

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

namespace ADMM

open ConsensusADMM
open scoped MatrixOrder

/-- The positive valid initial prefixes of uniform ADMM convergence are bounded above, and
the period-48 projection cycle gives a strict upper bound at the critical relaxation factor
for their supremum, independently of any lower convergence estimate. -/
theorem prefix_bddAbove_and_endpoint_lt_criticalFactor :
    BddAbove {c : ℝ | 0 < c ∧ ∀ t, 0 < t → t < c → UniformConvergenceAt t} ∧
      uniformConvergenceEndpoint < criticalFactor := by
  classical
  obtain ⟨S, hS⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := Period48.gramMatrix)).mp
    Period48.gramMatrix_posDef.posSemidef.nonneg
  have factor : S.transpose * S = Period48.gramMatrix := by
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hS.symm
  obtain ⟨hpos, htwo, hcycle, hn, hs⟩ := Period48.Realization.strictificationHypotheses S factor
  constructor
  · obtain ⟨_, _, eta, nu, hstrict, hn', _⟩ :=
      ConsensusADMM.IsProjectionCycle.strictifyOneBlock criticalFactor
        (Period48.Realization.eta S) (Period48.Realization.nu S criticalFactor)
        (by norm_num) hpos htwo hcycle hn hs
    have hfail := ConsensusADMM.IsProjectionCycle.not_uniformConvergenceAt criticalFactor
      eta nu (by norm_num) hpos hstrict.isProjectionCycle hn'
    exact prefix_bddAbove_of_not_uniformConvergenceAt hpos hfail
  · exact ConsensusADMM.IsProjectionCycle.uniformConvergenceEndpoint_lt criticalFactor
      (Period48.Realization.eta S) (Period48.Realization.nu S criticalFactor)
      (by norm_num) hpos htwo hcycle hn hs

end ADMM
