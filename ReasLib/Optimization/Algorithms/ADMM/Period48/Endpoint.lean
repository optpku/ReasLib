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
