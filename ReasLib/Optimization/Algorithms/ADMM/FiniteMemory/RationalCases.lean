/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseLookups
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalInterpolationWeights
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateStorage
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryTwoLowerDescent
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointDescent
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemorySixLowerDescent
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemorySixUpperDescent
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryEightLowerDescent
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryEightUpperDescent
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointPivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperLowerPivots
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalReconstruction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact rational interval certificates for ADMM

Four rational tables give finite-memory certificates on adjoining closed
intervals of the multiplier step size. The validity checks verify table
dimensions and nonnegative weights, symmetry of endpoint storage,
annihilation of constant modes by the descent matrices, and strict
pivot bounds for the endpoint matrix tests.

Together the four intervals give a certificate for every multiplier
step size in `[3/2, 377/200]`, including the shared endpoints.
-/

public section

open scoped BigOperators

namespace ADMM.FiniteMemory.Reconstruction

/-- The first rational table has the stated endpoints and exact lengths for the
negative-lag and packed interpolation lists in block `.F` and the lower-endpoint storage triangle. -/
theorem caseOne_spec :
    (caseOne.gammaLower, caseOne.gammaUpper, (caseOne.lagMinus .F).length,
      (caseOne.packedMu .F).length, (caseOne.upperTriangle .lower).length) =
      (3 / 2, 17 / 10, 2, 4, 10) := by
  -- Reduce the stored scalar projections and the three concrete mapped-list lengths.
  norm_num [caseOne, RationalCase.ofNumerators, RationalCase.rationalList]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6400000 in
/-- The table `caseOne` satisfies the exact rational validity checks, including
scalar positivity, table dimensions, and nonnegative weights. At both endpoints,
the terminal storage is symmetric, the descent matrix annihilates the constant modes,
and the descent and lower matrices satisfy the strict pivot bounds. -/
theorem caseOneValid : Valid caseOne := by
  apply Valid.ofChecks
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact caseOne_reconstructMu_nonneg
  · intro e
    cases e
    · exact RationalCertificates.CaseOne.Lower.MatrixBridge.terminal_symm
    · exact RationalCertificates.CaseOne.Upper.MatrixBridge.terminal_symm
  · intro e
    cases e
    · exact (RationalCertificates.CaseOne.Lower.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseOne.Lower.MatrixBridge.storage_eq).1
    · exact (RationalCertificates.CaseOne.Upper.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseOne.Upper.MatrixBridge.storage_eq).1
  · intro e
    cases e
    · exact (RationalCertificates.CaseOne.Lower.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseOne.Lower.MatrixBridge.storage_eq).2
    · exact (RationalCertificates.CaseOne.Upper.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseOne.Upper.MatrixBridge.storage_eq).2
  · intro e
    cases e
    · exact RationalCertificates.CaseOne.Lower.MatrixBridge.lowerMatrix_positivePivots
    · exact RationalCertificates.CaseOne.Upper.MatrixBridge.lowerPositive

/-- The real function-value storage for the memory-two rational certificate, scaled by
`500000`, is a four-term linear combination of the values in the two blocks. -/
theorem caseOne_valueStorage (Φ : Block → Fin 2 → ℝ) :
    500000 *
        (∑ b : Block, ∑ d : Fin 2,
          ADMM.FiniteMemory.lagCoefficient (lagMinusNNReal caseOneValid)
            (lagPlusNNReal caseOneValid) b d * Φ b d) =
      -17475 * Φ .F 0 + 14011 * Φ .F 1 - 21753 * Φ .J 0 + 18289 * Φ .J 1 := by
  have blocks : (Finset.univ : Finset Block) = {.F, .J} := by decide
  rw [blocks, Finset.sum_pair (by decide : Block.F ≠ Block.J)]
  norm_num [ADMM.FiniteMemory.lagCoefficient_apply, Fin.sum_univ_two,
    lagMinusNNReal_coe, lagPlusNNReal_coe, show ¬ (1 : Fin 2) ≤ 0 by decide] <;> ring

/-- Both current function values in the memory-two rational certificate have
strictly negative real lag coefficients. -/
theorem caseOne_currentLagCoefficients_neg :
    ADMM.FiniteMemory.lagCoefficient (lagMinusNNReal caseOneValid)
          (lagPlusNNReal caseOneValid) .F 0 < 0 ∧
      ADMM.FiniteMemory.lagCoefficient (lagMinusNNReal caseOneValid)
          (lagPlusNNReal caseOneValid) .J 0 < 0 := by
  norm_num [ADMM.FiniteMemory.lagCoefficient_apply, Fin.sum_univ_two,
    lagMinusNNReal_coe, lagPlusNNReal_coe]

/-- The reconstructed weights from the two generated indices of block `.F` to
the origin in the memory-two rational certificate, scaled by `100000000`. -/
theorem caseOne_firstOriginWeights :
    (100000000 * reconstructMu caseOne .F (some 0) none,
        100000000 * reconstructMu caseOne .F (some 1) none) =
      (1717, 1121) := by
  norm_num [reconstructMu_origin, lagCoefficient_apply, Fin.sum_univ_two,
    show ¬ (1 : Fin 2) ≤ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide]

/-- The outgoing-minus-incoming interpolation weight at the current index of
block `.F` in the memory-two rational certificate equals the negative
current-value coefficient `-699 / 20000`. -/
theorem caseOne_firstBalance :
    reconstructMu caseOne .F (some 0) none +
          reconstructMu caseOne .F (some 0) (some 1) -
        reconstructMu caseOne .F none (some 0) -
      reconstructMu caseOne .F (some 1) (some 0) = -699 / 20000 ∧
    (-699 / 20000 : ℚ) =
      lagCoefficient caseOne .F 0 := by
  have coefficient : (-699 / 20000 : ℚ) = lagCoefficient caseOne .F 0 := by
    norm_num [lagCoefficient_apply, Fin.sum_univ_two]
  refine ⟨?_, coefficient⟩
  have balance := reconstructMu_balance caseOne .F 0
  simp only [Fintype.sum_option, Fin.sum_univ_two, reconstructMu_diag, zero_add, add_zero]
    at balance
  simpa only [sub_sub, ← coefficient] using balance

/-- The second rational table has the stated endpoints and exact lengths for the
negative-lag and packed interpolation lists in block `.F` and the lower-endpoint storage triangle. -/
theorem caseTwo_spec :
    (caseTwo.gammaLower, caseTwo.gammaUpper, (caseTwo.lagMinus .F).length,
      (caseTwo.packedMu .F).length, (caseTwo.upperTriangle .lower).length) =
      (17 / 10, 187 / 100, 6, 36, 78) := by
  -- Reduce the stored scalar projections and the three concrete mapped-list lengths.
  norm_num [caseTwo, RationalCase.ofNumerators, RationalCase.rationalList]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- The table `caseTwo` satisfies the exact rational validity checks, including
scalar positivity, table dimensions, and nonnegative weights. At both endpoints,
the terminal storage is symmetric, the descent matrix annihilates the constant modes,
and the descent and lower matrices satisfy the strict pivot bounds. -/
theorem caseTwoValid : Valid caseTwo := by
  apply Valid.ofChecks
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact RationalCertificates.CaseTwo.Lower.MatrixBridge.mu_nonneg
  · intro e
    cases e
    · exact RationalCertificates.CaseTwo.Lower.MatrixBridge.terminal_symm
    · exact RationalCertificates.CaseTwo.Upper.MatrixBridge.terminal_symm
  · intro e
    cases e
    · exact (RationalCertificates.CaseTwo.Lower.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseTwo.Lower.MatrixBridge.storage_eq).1
    · exact (RationalCertificates.CaseTwo.Upper.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseTwo.Upper.MatrixBridge.storage_eq).1
  · intro e
    cases e
    · exact (RationalCertificates.CaseTwo.Lower.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseTwo.Lower.MatrixBridge.storage_eq).2
    · exact (RationalCertificates.CaseTwo.Upper.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseTwo.Upper.MatrixBridge.storage_eq).2
  · intro e
    cases e
    · exact RationalCertificates.CaseTwo.Lower.MatrixBridge.lowerMatrix_positivePivots
    · exact RationalCertificates.CaseTwo.Upper.MatrixBridge.lowerPositive

/-- The third rational table has the stated endpoints and exact lengths for the
negative-lag and packed interpolation lists in block `.F` and the lower-endpoint storage triangle. -/
theorem caseThree_spec :
    (caseThree.gammaLower, caseThree.gammaUpper, (caseThree.lagMinus .F).length,
      (caseThree.packedMu .F).length, (caseThree.upperTriangle .lower).length) =
      (187 / 100, 47 / 25, 8, 64, 136) := by
  -- Reduce the stored scalar projections and the three concrete mapped-list lengths.
  norm_num [caseThree, RationalCase.ofNumerators, RationalCase.rationalList]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6400000 in
/-- The table `caseThree` satisfies the exact rational validity checks, including
scalar positivity, table dimensions, and nonnegative weights. At both endpoints,
the terminal storage is symmetric, the descent matrix annihilates the constant modes,
and the descent and lower matrices satisfy the strict pivot bounds. -/
theorem caseThreeValid : Valid caseThree := by
  apply Valid.ofChecks
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact caseThree_reconstructMu_nonneg
  · intro e
    cases e
    · exact RationalCertificates.CaseThree.Lower.MatrixBridge.terminal_symm
    · exact RationalCertificates.CaseThree.Upper.MatrixBridge.terminal_symm
  · intro e
    cases e
    · exact (RationalCertificates.CaseThree.Lower.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseThree.Lower.MatrixBridge.storage_eq).1
    · exact (RationalCertificates.CaseThree.Upper.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseThree.Upper.MatrixBridge.storage_eq).1
  · intro e
    cases e
    · exact (RationalCertificates.CaseThree.Lower.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseThree.Lower.MatrixBridge.storage_eq).2
    · exact (RationalCertificates.CaseThree.Upper.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseThree.Upper.MatrixBridge.storage_eq).2
  · intro e
    cases e
    · exact RationalCertificates.CaseThree.Lower.MatrixBridge.lowerMatrix_positivePivots
    · exact RationalCertificates.CaseThree.Upper.MatrixBridge.lowerPositive

/-- The fourth rational table has the stated endpoints and exact lengths for the
negative-lag and packed interpolation lists in block `.F` and the lower-endpoint storage triangle. -/
theorem caseFour_spec :
    (caseFour.gammaLower, caseFour.gammaUpper, (caseFour.lagMinus .F).length,
      (caseFour.packedMu .F).length, (caseFour.upperTriangle .lower).length) =
      (47 / 25, 377 / 200, 8, 64, 136) := by
  -- Reduce the stored scalar projections and the three concrete mapped-list lengths.
  norm_num [caseFour, RationalCase.ofNumerators, RationalCase.rationalList]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6400000 in
/-- The table `caseFour` satisfies the exact rational validity checks, including
scalar positivity, table dimensions, and nonnegative weights. At both endpoints,
the terminal storage is symmetric, the descent matrix annihilates the constant modes,
and the descent and lower matrices satisfy the strict pivot bounds. -/
theorem caseFourValid : Valid caseFour := by
  apply Valid.ofChecks
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact caseFour_reconstructMu_nonneg
  · intro e
    cases e
    · exact RationalCertificates.CaseFour.Lower.MatrixBridge.terminal_symm
    · exact RationalCertificates.CaseFour.Upper.MatrixBridge.terminal_symm
  · intro e
    cases e
    · exact (RationalCertificates.CaseFour.Lower.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseFour.Lower.MatrixBridge.storage_eq).1
    · exact (RationalCertificates.CaseFour.Upper.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseFour.Upper.MatrixBridge.storage_eq).1
  · intro e
    cases e
    · exact (RationalCertificates.CaseFour.Lower.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseFour.Lower.MatrixBridge.storage_eq).2
    · exact (RationalCertificates.CaseFour.Upper.MatrixBridge.descentMatrix_kernel_and_positivePivots
        RationalCertificates.CaseFour.Upper.MatrixBridge.storage_eq).2
  · intro e
    cases e
    · exact RationalCertificates.CaseFour.Lower.MatrixBridge.lowerMatrix_positivePivots
    · exact RationalCertificates.CaseFour.Upper.MatrixBridge.lowerPositive

/-- The four endpoint pairs test `224` pivots across their sixteen exact matrices. -/
theorem allCasesPivotCount :
    4 * (2 * (2 + 1)) + 4 * (2 * (6 + 1)) +
      4 * (2 * (8 + 1)) + 4 * (2 * (8 + 1)) = 224 := by
  -- Normalize the four closed natural-number contributions.
  norm_num

/-- The four adjoining exact rational certificates give a finite-memory ADMM certificate
for every relaxation parameter in the closed interval `[3/2, 377/200]`, including every
shared endpoint. -/
theorem exists_certificate {γ : ℝ}
    (hlower : (3 : ℝ) / 2 ≤ γ) (hupper : γ ≤ (377 : ℝ) / 200) :
    ∃ ℓ : ℕ, Nonempty (Certificate ℓ γ) := by
  by_cases h₁ : γ ≤ (17 : ℝ) / 10
  · refine ⟨2, ⟨toIntervalCertificate caseOneValid γ ?_ ?_⟩⟩
    · rw [show caseOne.gammaLower = (3 : ℚ) / 2 from congrArg Prod.fst caseOne_spec]
      simpa only [Rat.cast_div, Rat.cast_ofNat] using hlower
    · rw [show caseOne.gammaUpper = (17 : ℚ) / 10 from congrArg (fun t => t.2.1) caseOne_spec]
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h₁
  · by_cases h₂ : γ ≤ (187 : ℝ) / 100
    · refine ⟨6, ⟨toIntervalCertificate caseTwoValid γ ?_ ?_⟩⟩
      · rw [show caseTwo.gammaLower = (17 : ℚ) / 10 from congrArg Prod.fst caseTwo_spec]
        simpa only [Rat.cast_div, Rat.cast_ofNat] using le_of_not_ge h₁
      · rw [show caseTwo.gammaUpper = (187 : ℚ) / 100 from congrArg (fun t => t.2.1) caseTwo_spec]
        simpa only [Rat.cast_div, Rat.cast_ofNat] using h₂
    · by_cases h₃ : γ ≤ (47 : ℝ) / 25
      · refine ⟨8, ⟨toIntervalCertificate caseThreeValid γ ?_ ?_⟩⟩
        · rw [show caseThree.gammaLower = (187 : ℚ) / 100 from congrArg Prod.fst caseThree_spec]
          simpa only [Rat.cast_div, Rat.cast_ofNat] using le_of_not_ge h₂
        · rw [show caseThree.gammaUpper = (47 : ℚ) / 25 from
                congrArg (fun t => t.2.1) caseThree_spec]
          simpa only [Rat.cast_div, Rat.cast_ofNat] using h₃
      · refine ⟨8, ⟨toIntervalCertificate caseFourValid γ ?_ ?_⟩⟩
        · rw [show caseFour.gammaLower = (47 : ℚ) / 25 from congrArg Prod.fst caseFour_spec]
          simpa only [Rat.cast_div, Rat.cast_ofNat] using le_of_not_ge h₃
        · rw [show caseFour.gammaUpper = (377 : ℚ) / 200 from
                congrArg (fun t => t.2.1) caseFour_spec]
          simpa only [Rat.cast_div, Rat.cast_ofNat] using hupper

end ADMM.FiniteMemory.Reconstruction
