/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointMatrixData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalUpperEndpointMatrixData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-! Exact rational entries of the candidate matrices for
the memory-eight ADMM certificate at the upper endpoint `47/25`. -/

public section

set_option linter.style.longLine false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

generate_rational_lookups lookup_literalQ from literalQ
  with_doc "Exact entry of the candidate supply matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalAction from literalAction
  with_doc "Exact entry of the supply matrix action on the two scalar modes at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalPrefix from literalPrefix
  with_doc "Exact entry of the signed cumulative prefix matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalA from literalA
  with_doc "Exact entry of the leading block of the candidate storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalT from literalT
  with_doc "Exact entry of the off-diagonal block of the candidate storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalW from literalW
  with_doc "Exact entry of the terminal block of the candidate storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalP from literalP
  with_doc "Exact entry of the full candidate storage matrix at row `{row}` and column `{column}`."

section

open MatrixAssembly

generate_rational_lookups lookup_descent from literalDescent
  with_doc "Exact entry of the rational descent candidate at row `{row}` and column `{column}`."

generate_rational_lookups lookup_previous from MatrixAssembly.previousPadding literalP
  with_doc "Exact entry of the previous-history padding of `literalP` at row `{row}` and column `{column}`."

generate_rational_lookups lookup_current from MatrixAssembly.currentPadding literalP
  with_doc "Exact entry of the current-history padding of `literalP` at row `{row}` and column `{column}`."

end

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge
