/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCases
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.LowerDescentEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalAffineDescentEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalAffineLowerEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateLookups
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateStorage
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointPivots
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerMatrixEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryEightLowerDescent
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryEightUpperDescent
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperDescentEntries
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperLowerPivots
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine extrapolation of rational ADMM certificate matrices

The descent and storage lower-bound matrices for the memory-eight
certificate are extrapolated to `377 / 200 + 1 / 100000000` from the
two rational endpoint matrices. The leading principal descent block
and the full lower-bound matrix agree with their tabulated candidates.
The extrapolated matrices are symmetric, the descent matrix annihilates
the constant modes, and casting the rational matrices to the reals
recovers the tests at the extrapolated parameter.
-/

@[expose] public section

namespace ADMM.FiniteMemory.Reconstruction.EndpointLower

/-- The memory-eight extrapolation point, `1 / 100000000` above the upper endpoint `377 / 200`. -/
noncomputable def gamma : ℝ := 377 / 200 + 1 / 100000000

/-- The full rational descent matrix obtained by affine extrapolation of the
memory-eight endpoint descent matrices. -/
def descentQ : Matrix (Fin 10 × Fin 2) (Fin 10 × Fin 2) ℚ :=
  (-1 / 500000 : ℚ) • descentMatrix caseFour .lower +
    (500001 / 500000 : ℚ) • descentMatrix caseFour .upper

/-- The rational lower matrix obtained by affine extrapolation of the
memory-eight endpoint lower matrices. -/
def lowerQ : Matrix (Fin 9 × Fin 2) (Fin 9 × Fin 2) ℚ :=
  (-1 / 500000 : ℚ) • lowerMatrix caseFour .lower +
    (500001 / 500000 : ℚ) • lowerMatrix caseFour .upper

/-- The leading principal block of the rational descent matrix at the lower
memory-eight endpoint equals its tabulated descent candidate. -/
lemma originalPrincipalLower : descentPrincipal caseFour .lower =
    RationalCertificates.CaseFour.Lower.Descent.candidateK := by
  ext i j
  rw [descentPrincipal_apply,
    RationalCertificates.CaseFour.Lower.MatrixBridge.descentMatrix_eq_literalDescent
      RationalCertificates.CaseFour.Lower.MatrixBridge.storage_eq]
  exact RationalCertificates.CaseFour.Lower.MatrixBridge.literalDescent_castSucc_apply i j

/-- The leading principal block of the rational descent matrix at the upper
memory-eight endpoint equals its tabulated descent candidate. -/
lemma originalPrincipalUpper : descentPrincipal caseFour .upper =
    RationalCertificates.CaseFour.Upper.Descent.candidateK := by
  ext i j
  rw [descentPrincipal_apply,
    RationalCertificates.CaseFour.Upper.MatrixBridge.descentMatrix_eq_literalDescent
      RationalCertificates.CaseFour.Upper.MatrixBridge.storage_eq]
  exact RationalCertificates.CaseFour.Upper.MatrixBridge.cachedDescentPrincipal i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- Every entry of the leading principal block of the extrapolated descent matrix
agrees exactly with the corresponding entry of the rational descent candidate. -/
theorem descentPrincipal_eq_candidate :
    (fun i j : Fin 9 × Fin 2 => descentQ (i.1.castSucc, i.2)
      (j.1.castSucc, j.2)) = Descent.candidateK := by
  ext i j
  change (-1 / 500000 : ℚ) * descentPrincipal caseFour .lower i j +
    (500001 / 500000 : ℚ) * descentPrincipal caseFour .upper i j = _
  rw [originalPrincipalLower, originalPrincipalUpper]
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- Every entry of the extrapolated lower matrix agrees exactly with the
corresponding entry of the rational lower candidate. -/
theorem lower_eq_candidate : lowerQ = Lower.candidateK := by
  rw [lowerQ, RationalCertificates.CaseFour.Lower.MatrixBridge.lowerMatrix_eq_candidate,
    RationalCertificates.CaseFour.Upper.MatrixBridge.lowerMatrix_eq_candidate]
  decide +kernel

/-- The full extrapolated rational descent matrix is symmetric. -/
lemma descentQ_symm : descentQ.IsSymm := by
  have h (e : Endpoint) : (descentMatrix caseFour e).IsSymm :=
    _root_.ADMM.FiniteMemory.Reconstruction.matrixOfQuadratic_isSymm _
  exact ((h .lower).smul _).add ((h .upper).smul _)

/-- The extrapolated rational lower matrix is symmetric. -/
lemma lowerQ_symm : lowerQ.IsSymm := by
  have h (e : Endpoint) : (lowerMatrix caseFour e).IsSymm :=
    _root_.ADMM.FiniteMemory.Reconstruction.matrixOfQuadratic_isSymm _
  exact ((h .lower).smul _).add ((h .upper).smul _)

/-- The full extrapolated descent matrix annihilates both stacked constant modes. -/
lemma descentQ_kernel : descentQ * constantModes 10 = 0 := by
  simp only [descentQ, Matrix.add_mul, Matrix.smul_mul,
    caseFourValid.descent_kernel, smul_zero, add_zero]

/-- The affine coordinate of `gamma` relative to the memory-eight endpoints
is exactly `500001 / 500000`. -/
lemma theta_value :
    (gamma - (caseFour.gammaLower : ℝ)) /
      ((caseFour.gammaUpper : ℝ) - caseFour.gammaLower) = 500001 / 500000 := by
  norm_num [gamma, caseFour, RationalCase.ofNumerators]

/-- The real memory-eight descent matrix at `gamma`, formed with the
original lag weights and affine storage, is the cast of `descentQ`. -/
lemma descent_cast :
    ADMM.FiniteMemory.descentMatrix gamma caseFour.omega caseFour.epsilon
      (lagMinusNNReal caseFourValid) (lagPlusNNReal caseFourValid)
      (intervalStorage caseFour gamma) = castMatrix descentQ := by
  rw [intervalDescentMatrix_eq_affine caseFourValid gamma]
  simp only [theta_value]
  change (1 - (500001 : ℝ) / 500000) •
      ADMM.FiniteMemory.descentMatrix (endpointGamma caseFour .lower) caseFour.omega
        caseFour.epsilon (lagMinusNNReal caseFourValid) (lagPlusNNReal caseFourValid)
        (endpointStorage caseFour .lower) +
    ((500001 : ℝ) / 500000) •
      ADMM.FiniteMemory.descentMatrix (endpointGamma caseFour .upper) caseFour.omega
        caseFour.epsilon (lagMinusNNReal caseFourValid) (lagPlusNNReal caseFourValid)
        (endpointStorage caseFour .upper) = _
  rw [← cast_descentMatrix caseFourValid .lower, ← cast_descentMatrix caseFourValid .upper]
  ext i j
  simp only [castMatrix_apply, descentQ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The real memory-eight lower matrix at `gamma`, formed with the
original multiplier weights and affine storage, is the cast of `lowerQ`. -/
lemma lower_cast :
    ADMM.FiniteMemory.lowerMatrix gamma caseFour.zeta (intervalStorage caseFour gamma)
      (muNNReal caseFourValid) = castMatrix lowerQ := by
  rw [intervalLowerMatrix_eq_affine caseFourValid gamma]
  simp only [theta_value]
  change (1 - (500001 : ℝ) / 500000) •
      ADMM.FiniteMemory.lowerMatrix (endpointGamma caseFour .lower) caseFour.zeta
        (endpointStorage caseFour .lower) (muNNReal caseFourValid) +
    ((500001 : ℝ) / 500000) •
      ADMM.FiniteMemory.lowerMatrix (endpointGamma caseFour .upper) caseFour.zeta
        (endpointStorage caseFour .upper) (muNNReal caseFourValid) = _
  rw [← cast_lowerMatrix caseFourValid .lower, ← cast_lowerMatrix caseFourValid .upper]
  ext i j
  simp only [castMatrix_apply, lowerQ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

end ADMM.FiniteMemory.Reconstruction.EndpointLower
