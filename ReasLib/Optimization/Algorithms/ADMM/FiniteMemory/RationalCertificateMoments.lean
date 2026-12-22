/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseThreeInterpolationWeights
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalInterpolationMoments
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMoments

/-!
# Verification of rational interpolation moments

For the memory-two upper endpoint and two memory-eight upper endpoints, the
tabulated interpolation moments equal the sums of position differences weighted
by the corresponding rational interpolation coefficients. The identities hold
for each function block, each interpolation coordinate (including the origin),
and each paired history coordinate.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction

open MatrixAssembly
open RationalCertificates.CaseOne.Upper.MatrixBridge

/-- For each block, optional interpolation coordinate, and paired history coordinate, the
memory-two upper moment table equals the finite sum of position differences weighted by the
literal rational interpolation weights. -/
theorem caseOneUpper_interpolationMoment_eq_literal
    (b : Block) (d : Option (Fin 2)) (i : Fin 3 × Fin 2) :
    interpolationMoment literalMu b d i = literalMoment b d i := by
  revert b d i
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- The shared moment table for CaseThree sums position differences weighted
by the same exact rational interpolation weights at both endpoints. -/
theorem caseThreeUpper_interpolationMoment_eq_literal
    (b : Block) (d : Option (Fin 8)) (i : Fin 9 × Fin 2) :
    interpolationMoment RationalCertificates.CaseThree.InterpolationWeights.literalMu b d i =
      RationalCertificates.CaseThree.Upper.MatrixBridge.literalMoment b d i := by
  revert b d i
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- Each entry of the memory-eight upper-endpoint moment table is the finite sum of
position differences weighted by the exact rational interpolation weights. -/
theorem caseFourUpper_interpolationMoment_eq_literal
    (b : Block) (d : Option (Fin 8)) (i : Fin 9 × Fin 2) :
    interpolationMoment RationalCertificates.CaseFour.InterpolationWeights.literalMu b d i =
      RationalCertificates.CaseFour.Upper.MatrixBridge.literalMoment b d i := by
  revert b d i
  decide +kernel

end ADMM.FiniteMemory.Reconstruction
