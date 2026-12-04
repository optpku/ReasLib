module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramSupport
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.SparsePairing

/-!
# The period-1024 upper bound on uniform ADMM convergence

Certified Gram interval bounds give strict phase-zero support inequalities for
both blocks of the Fourier orbit against the origin and every other phase.
A positive lower bound for the squared multiplier displacement makes the
phase-zero primal residual nonzero. The resulting periodic counterexample
puts the uniform convergence endpoint strictly below the upper test factor.
-/

public section

namespace ConsensusADMM.RefinedEndpoint.Certificate

open Period1024
open scoped RealInnerProductSpace

/-- At the upper test factor, the first-block phase-zero normal of the period-1024
Fourier orbit gives strictly positive support products against the origin and every
nonzero phase. -/
theorem first_zeroPhase_strictSupports :
    ZeroPhaseStrictSupports (imageVertex eta scaledMultiplier)
      (firstSupportNormal ADMM.RefinedEndpoint.upper eta scaledMultiplier) := by
  have hq : (0 : ℝ) < upperDenominator := by exact_mod_cast upperDenominator_pos
  constructor
  · have hp := pos_of_gramInterval_lower_pos
      (pairNumerator_contains firstNormalNumerator (firstTarget 0))
      (firstSupport_lower_pos ⟨0, by decide⟩)
    rw [firstNormal_sparseValue, firstTarget_zero, real_inner_smul_left] at hp
    exact (mul_pos_iff_of_pos_left hq).mp hp
  · intro j hj
    have hjval : 0 < j.val := by
      by_contra h
      have hz : j.val = 0 := by omega
      apply hj
      exact (ZMod.val_eq_zero j).mp hz
    have hN : j.val < 1024 := j.val_lt
    have hp := pos_of_gramInterval_lower_pos
      (pairNumerator_contains firstNormalNumerator (firstTarget j.val))
      (firstSupport_lower_pos ⟨j.val, hN⟩)
    rw [firstNormal_sparseValue, firstTarget_pos j.val hjval hN,
      real_inner_smul_left, ZMod.natCast_zmod_val] at hp
    exact (mul_pos_iff_of_pos_left hq).mp hp

/-- At the upper test factor, the second-block phase-zero normal of the period-1024
Fourier orbit gives strictly positive support products against the origin and every
nonzero phase. -/
theorem second_zeroPhase_strictSupports :
    ZeroPhaseStrictSupports eta
      (secondSupportNormal ADMM.RefinedEndpoint.upper scaledMultiplier) := by
  have hq : (0 : ℝ) < upperDenominator := by exact_mod_cast upperDenominator_pos
  constructor
  · have hp := pos_of_gramInterval_lower_pos
      (pairNumerator_contains secondNormalNumerator (secondTarget 0))
      (secondSupport_lower_pos ⟨0, by decide⟩)
    rw [secondNormal_sparseValue, secondTarget_zero, real_inner_smul_left] at hp
    exact (mul_pos_iff_of_pos_left hq).mp hp
  · intro j hj
    have hjval : 0 < j.val := by
      by_contra h
      have hz : j.val = 0 := by omega
      apply hj
      exact (ZMod.val_eq_zero j).mp hz
    have hN : j.val < 1024 := j.val_lt
    have hp := pos_of_gramInterval_lower_pos
      (pairNumerator_contains secondNormalNumerator (secondTarget j.val))
      (secondSupport_lower_pos ⟨j.val, hN⟩)
    rw [secondNormal_sparseValue, secondTarget_pos j.val hjval hN,
      real_inner_smul_left, ZMod.natCast_zmod_val] at hp
    exact (mul_pos_iff_of_pos_left hq).mp hp

/-- The squared norm of the phase-zero scaled multiplier displacement is strictly
positive, so the primal residual at that phase is nonzero. -/
theorem displacement_zero_norm_sq_pos : 0 < ‖displacement scaledMultiplier 0‖ ^ 2 := by
  have hp := pos_of_gramInterval_lower_pos (pairNumerator_contains residualVector residualVector)
    residualNorm_lower_pos
  rw [residual_sparseValue, real_inner_self_eq_norm_sq] at hp
  exact hp

end ConsensusADMM.RefinedEndpoint.Certificate

namespace ADMM.RefinedEndpoint

/-- The concrete period-1024 Fourier certificate gives a strict upper bound on the
uniform ADMM convergence endpoint at the upper test factor. -/
theorem uniformConvergenceEndpoint_lt_upper : ADMM.uniformConvergenceEndpoint < upper := by
  exact ConsensusADMM.RefinedEndpoint.Period1024.endpoint_lt_upper_of_supports
    ConsensusADMM.RefinedEndpoint.Certificate.first_zeroPhase_strictSupports
    ConsensusADMM.RefinedEndpoint.Certificate.second_zeroPhase_strictSupports
    ConsensusADMM.RefinedEndpoint.Certificate.displacement_zero_norm_sq_pos

end ADMM.RefinedEndpoint
