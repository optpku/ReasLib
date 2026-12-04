/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalAffineMatrices
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalAffineDescentPivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalAffineLowerPivots
import Mathlib.Tactic.NormNum

/-!
# A finite-memory certificate above 377/200

The fourth rational case supplies fixed weights and a storage matrix affine
in the relaxation factor. Exact pivot bounds verify the descent and storage
lower-bound matrices at `377/200 + 1/100000000`, giving a memory-eight
certificate there.

The certificate at `377/200` has the same weights and scalar parameters.
Interpolating the storage matrices gives a certificate at every factor in
the closed interval between these two endpoints.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

@[expose] public section

namespace ADMM.FiniteMemory.Reconstruction.EndpointLower

/-- The fixed weights of the fourth rational case and its affine storage give a
memory-eight ADMM certificate at the extension point `gamma = 377/200 + 1/100000000`. -/
noncomputable def affineCertificate : Certificate 8 gamma where
  lagMinus := lagMinusNNReal caseFourValid
  lagPlus := lagPlusNNReal caseFourValid
  omega := caseFour.omega
  epsilon := caseFour.epsilon
  zeta := caseFour.zeta
  P := intervalStorage caseFour gamma
  μ := muNNReal caseFourValid
  memory_pos := caseFourValid.memory_pos
  gamma_pos := by norm_num [gamma]
  omega_pos := omega_cast_pos caseFourValid
  epsilon_pos := epsilon_cast_pos caseFourValid
  zeta_pos := zeta_cast_pos caseFourValid
  P_symm := intervalStorage_isSymm caseFourValid gamma
  μ_diag := muNNReal_diag caseFourValid
  value_balance := muNNReal_balance caseFourValid
  descent_psd := by
    rw [descent_cast]
    apply castMatrix_posSemidef_of_kernel_and_principalPivots
      descentQ_symm descentQ_kernel (threshold := 1 / 10000000) (by norm_num)
    rw [descentPrincipal_eq_candidate]
    exact Descent.candidatePositive
  lower_psd := by
    rw [lower_cast]
    apply castMatrix_posSemidef_of_positivePivots lowerQ_symm
      (threshold := 1 / 10000000) (by norm_num)
    rw [lower_eq_candidate]
    exact Lower.candidatePositive

/-- Interpolating the storage matrix gives a memory-eight ADMM certificate throughout
the closed interval `[377/200, gamma]`, with all six scalar and weight fields
shared with the certificate at `377/200`. -/
noncomputable def affineExtensionCertificate (t : ℝ)
    (hLower : (377 : ℝ) / 200 ≤ t) (hUpper : t ≤ gamma) : Certificate 8 t := by
  apply Certificate.interpolate (toEndpointCertificate caseFourValid .upper) affineCertificate
  · norm_num [endpointGamma, caseFour, RationalCase.ofNumerators, gamma]
  · simpa [endpointGamma, caseFour, RationalCase.ofNumerators] using hLower
  · exact hUpper
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end ADMM.FiniteMemory.Reconstruction.EndpointLower
