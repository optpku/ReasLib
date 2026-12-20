/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.ComplexRotation
public import ReasLib.Analysis.InnerProductSpace.FourierFamily
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle.Counterexample

/-!
# Fourier certificates for strict projection cycles

For complex Fourier families satisfying a unit-norm phase law, a common
diagonal plane rotation advances both families by one phase. The squared
norm of the displacement between consecutive phases is the sum of the
squared coordinate displacements.

For a cycle of at least two phases and a relaxation factor in `(0, 2)`,
strict support at phase zero for both blocks together with a nonzero
multiplier displacement places the factor above the uniform ADMM
convergence endpoint.
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace ConsensusADMM.RefinedEndpoint

variable {K : Type*} {N : ℕ}

/-- If the phase-one factors have unit norm and satisfy the cyclic successor law,
the same diagonal plane rotation advances both Fourier families. -/
theorem fourierFamily_hasOrthogonalCyclicSymmetry [Fintype K]
    (χ : K → ZMod N → ℂ) (hunit : ∀ h, ‖χ h 1‖ = 1)
    (hphase : ∀ h i, χ h (i + 1) = χ h 1 * χ h i)
    (a b : K → ℂ) :
    ProjectionCycle.HasOrthogonalCyclicSymmetry (fourierFamily χ a) (fourierFamily χ b) := by
  refine ProjectionCycle.hasOrthogonalCyclicSymmetry_iff.mpr
    ⟨EuclideanSpace.diagonalRotation (fun h ↦ χ h 1) hunit, fun i ↦ ⟨?_, ?_⟩⟩
  all_goals
    apply PiLp.ext
    intro h
    simp only [EuclideanSpace.diagonalRotation_apply, fourierFamily_apply, hphase, mul_assoc]

/-- The squared norm of a Fourier displacement is the sum of the squared norms
of the coordinate differences from the preceding phase. -/
theorem fourier_displacement_norm_sq [Fintype K] (χ : K → ZMod N → ℂ) (a : K → ℂ)
    (i : ZMod N) :
    ‖displacement (fourierFamily χ a) i‖ ^ 2 =
      ∑ h, ‖(χ h i - χ h (i - 1)) * a h‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro h _
  simp only [displacement, PiLp.sub_apply, fourierFamily_apply, sub_mul]

/-- For a cycle of at least two phases and `0 < γ < 2`, a unit-norm cyclic phase
law, strict phase-zero supports for both blocks, and a positive squared
multiplier displacement at phase zero put `γ` above the uniform ADMM convergence endpoint. -/
theorem endpoint_lt_of_fourier_phase_zero [Fintype K] [NeZero N] (γ : ℝ)
    (χ : K → ZMod N → ℂ) (a b : K → ℂ)
    (hN : 2 ≤ N) (hγ : 0 < γ) (hγtwo : γ < 2)
    (hunit : ∀ h, ‖χ h 1‖ = 1)
    (hphase : ∀ h i, χ h (i + 1) = χ h 1 * χ h i)
    (hfirst : ZeroPhaseStrictSupports (imageVertex (fourierFamily χ a) (fourierFamily χ b))
      (firstSupportNormal γ (fourierFamily χ a) (fourierFamily χ b)))
    (hsecond : ZeroPhaseStrictSupports (fourierFamily χ a)
      (secondSupportNormal γ (fourierFamily χ b)))
    (hresidual : 0 < ‖displacement (fourierFamily χ b) 0‖ ^ 2) :
    ADMM.uniformConvergenceEndpoint < γ := by
  exact endpoint_lt_of_scaled_zeroPhase γ _ _ hN hγ hγtwo
    (fourierFamily_hasOrthogonalCyclicSymmetry χ hunit hphase a b) hfirst hsecond hresidual

end ConsensusADMM.RefinedEndpoint
