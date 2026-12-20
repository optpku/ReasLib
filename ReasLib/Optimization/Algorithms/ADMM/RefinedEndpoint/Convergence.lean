/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint
public import ReasLib.Optimization.Algorithms.ADMM.UniformConvergence

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.LowerCoercivity
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Convergence
import ReasLib.Optimization.Algorithms.ADMM.Convergence
import ReasLib.Optimization.Algorithms.ADMM.ImageConvergence
import ReasLib.Optimization.Algorithms.ADMM.Period48.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convergence near the refined ADMM endpoint

A positive unit-circle coercivity margin for the balanced lag weights yields convergence
of the reduced trajectory for relaxation factors in `(1, 2)`. The reduced limit
then gives the full convergence conclusions for the original matrix problem.

A lower coercivity certificate combines with the classical convergence range to
give convergence through the refined lower test factor and on a positive extension
past it. Together with a strict upper bound, this encloses the uniform convergence
endpoint in an interval of known rational width.
-/

@[expose] public section

namespace ADMM.RefinedEndpoint

open FiniteMemory UnitCircle

/-- For closed proper convex objectives admitting a KKT triple and positive penalty,
every exact trajectory has the full convergence limits for every positive relaxation factor
up to and including the refined lower test factor. -/
def ConvergesThroughLower : Prop :=
  ∀ {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m),
    IsClosedProperConvex P.f → IsClosedProperConvex P.g →
    (∃ x y multiplier, P.IsKKT x y multiplier) → ∀ {β γ : ℝ},
    0 < β → 0 < γ → γ ≤ lower →
    ∀ z : Trajectory P β γ, Trajectory.HasConvergenceLimits z

/-- The refined lower test factor lies strictly below the uniform-convergence endpoint.
A valid convergence prefix extending strictly beyond the test factor certifies this comparison. -/
def IsLowerBound : Prop := lower < uniformConvergenceEndpoint

/-- The uniform-convergence endpoint lies strictly below the refined upper test factor,
the factor used in the 1024-phase counterexample. -/
def IsUpperBound : Prop := uniformConvergenceEndpoint < upper

/-- The refined test factors strictly enclose the uniform-convergence endpoint, and
their difference equals the specified exact rational width. -/
def EnclosesUniformEndpoint : Prop :=
  IsLowerBound ∧ IsUpperBound ∧
    upper - lower = (2171721 : ℝ) / 12500000000000

/-- The two strict comparisons give the refined enclosure with its exact width. -/
theorem enclosesUniformEndpoint_of_bounds
    (hLower : IsLowerBound) (hUpper : IsUpperBound) :
    EnclosesUniformEndpoint :=
  ⟨hLower, hUpper, RefinedEndpoint.width⟩

/-- On the relaxation interval `(1, 2)`, coercivity of the fixed balanced refined
lag weights with margin `Data.kappa` gives full convergence of an exact matrix ADMM
trajectory under the supplied reduced convergence criterion. -/
theorem hasConvergenceLimits_of_coercivity
    (hC1 : ReducedConvergenceCriterion) {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : IsClosedProperConvex P.f) (hg : IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β γ : ℝ}
    (hβ : 0 < β) (hγone : 1 < γ) (hγtwo : γ < 2)
    (hCircle : HasCoercivityBound paperWeights γ (Data.kappa : ℝ))
    (z : Trajectory P β γ) : z.HasConvergenceLimits := by
  have hγ : 0 < γ := lt_trans (by norm_num) hγone
  let rz := ReducedTrajectory.ofOriginal P hf hg hKKT hβ hγ z
  have hReducedKKT : ∃ q v u, ReducedIsKKT (P.reduced β).f (P.reduced β).g q v u := by
    obtain ⟨qStar, vStar, uStar, hstar⟩ := P.reduced_exists_kkt hf hg hKKT hβ hγ z
    refine ⟨qStar, vStar, uStar, ?_, ?_, ?_⟩
    · simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
        Matrix.one_mulVec] using hstar.feasible
    · simpa [Problem.reduced_A, Matrix.one_mulVec] using hstar.firstStationary
    · simpa [Problem.reduced_B, Matrix.one_mulVec] using hstar.secondStationary
  have hc := hC1 Data.historyLength paperWeights
    (by norm_num [Data.historyLength]) hγone hγtwo
    paperWeights_balancedMoments
    ⟨(Data.kappa : ℝ),
      Rat.cast_pos.mpr Data.kappa_pos, hCircle⟩
    (P.reduced β).f (P.reduced β).g
    (P.reducedFirst_isClosedProperConvex hf hg hKKT hβ hγ z)
    (P.reducedSecond_isClosedProperConvex hf hg hKKT hβ hγ z) hReducedKKT rz
  obtain ⟨qBar, vBar, uBar, hkkt, hstate, _, _, _⟩ := hc
  have hred : (P.reduced β).IsKKT qBar vBar uBar := by
    refine Problem.IsKKT.ofConditions ?_ ?_ ?_
    · simpa [Problem.reduced_A, Matrix.one_mulVec] using hkkt.2.1
    · simpa [Problem.reduced_B, Matrix.one_mulVec] using hkkt.2.2
    · simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
        Matrix.one_mulVec] using hkkt.1
  exact Trajectory.hasConvergenceLimits_of_reduced_limits P hf hg hKKT hβ hγ z hred
    hstate.fst_nhds hstate.snd_nhds.fst_nhds hstate.snd_nhds.snd_nhds

/-- A reduced convergence criterion and a lower coercivity certificate give full
trajectory convergence for every positive relaxation factor up to and including `lower`. -/
theorem convergesThroughLower_of_criterion
    (hC1 : ReducedConvergenceCriterion) (hC2 : HasLowerCoercivityCertificate) :
    ConvergesThroughLower := by
  obtain ⟨δ, hδ, htwo, hbound⟩ := hC2
  intro n₁ n₂ m P hf hg hKKT β γ hβ hγ hγL z
  by_cases hOld : γ ≤ (377 : ℝ) / 200
  · exact Trajectory.hasConvergenceLimits_of_le_classical P hf hg hKKT hβ hγ hOld z
  · apply hasConvergenceLimits_of_coercivity hC1 P hf hg hKKT hβ
      (by linarith [lt_of_not_ge hOld]) (by linarith) ?_ z
    exact hbound γ (le_of_not_ge hOld) (by linarith)

/-- A reduced convergence criterion and a lower coercivity certificate give a positive
convergence prefix extending strictly past `lower`, so the uniform endpoint exceeds `lower`. -/
theorem isLowerBound_of_criterion
    (hC1 : ReducedConvergenceCriterion) (hC2 : HasLowerCoercivityCertificate) :
    IsLowerBound := by
  obtain ⟨δ, hδ, htwo, hbound⟩ := hC2
  have hprefix : lower + δ ≤ uniformConvergenceEndpoint := by
    refine le_uniformConvergenceEndpoint_of_prefix (add_pos lower_pos hδ) ?_
      prefix_bddAbove_and_endpoint_lt_criticalFactor.1
    intro γ hγ hγUpper n₁ n₂ m P hf hg hKKT β hβ z
    have hc : z.HasConvergenceLimits := by
      by_cases hOld : γ ≤ (377 : ℝ) / 200
      · exact Trajectory.hasConvergenceLimits_of_le_classical P hf hg hKKT hβ hγ hOld z
      · apply hasConvergenceLimits_of_coercivity hC1 P hf hg hKKT hβ
          (by linarith [lt_of_not_ge hOld]) (by linarith) ?_ z
        exact hbound γ (le_of_not_ge hOld) hγUpper.le
    exact ⟨hc.2.2.1, hc.2.2.2⟩
  exact (lt_add_of_pos_right lower hδ).trans_le hprefix

/-- A reduced convergence criterion, a lower coercivity certificate, and a strict upper
comparison enclose the uniform endpoint with the exact width of the refined test interval. -/
theorem enclosesUniformEndpoint_of_criterion_and_upper
    (hC1 : ReducedConvergenceCriterion) (hC2 : HasLowerCoercivityCertificate)
    (hUpper : IsUpperBound) : EnclosesUniformEndpoint :=
  enclosesUniformEndpoint_of_bounds (isLowerBound_of_criterion hC1 hC2) hUpper

/-- A lower coercivity certificate gives full trajectory convergence through the
refined lower factor inclusively, by the unit-circle convergence criterion. -/
theorem convergesThroughLower_of_lowerCoercivity (hC2 : HasLowerCoercivityCertificate) :
    ConvergesThroughLower :=
  convergesThroughLower_of_criterion reducedConvergence_of_coercivity hC2

/-- A lower coercivity certificate places the uniform-convergence endpoint strictly
above the refined lower factor, by the unit-circle convergence criterion. -/
theorem isLowerBound_of_lowerCoercivity (hC2 : HasLowerCoercivityCertificate) :
    IsLowerBound :=
  isLowerBound_of_criterion reducedConvergence_of_coercivity hC2

end ADMM.RefinedEndpoint
