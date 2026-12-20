/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalLowerEndpointMatrixData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-! Exact rational entries of the matrix and interpolation weight candidates for
the memory-eight ADMM certificates at the lower endpoints `187/100` and `47/25`,
including the descent candidates and the two zero-padded embeddings of each
storage candidate. The generated lemmas use scalar coordinate
order, with the origin first for interpolation weights. -/

public section

set_option linter.style.longLine false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

generate_rational_lookups lookup_literalQ from literalQ
  with_doc "Exact entry of the candidate supply matrix at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalAction from literalAction
  with_doc "Exact entry of the candidate supply action on the constant modes at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalPrefix from literalPrefix
  with_doc "Exact entry of the candidate cumulative prefix of the supply action at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalA from literalA
  with_doc "Exact entry of the candidate leading storage block at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalT from literalT
  with_doc "Exact entry of the candidate off-diagonal storage block at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalW from literalW
  with_doc "Exact entry of the candidate terminal storage block at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalP from literalP
  with_doc "Exact entry of the candidate full storage matrix at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalMuF from literalMu .F
  with_doc "Exact candidate interpolation weight in block `F` for the ordered indices `{row}` and `{column}`."
generate_rational_lookups lookup_literalMuJ from literalMu .J
  with_doc "Exact candidate interpolation weight in block `J` for the ordered indices `{row}` and `{column}`."
generate_rational_lookups lookup_descent from literalDescent
  with_doc "Exact entry of the rational descent candidate at row `{row}` and column `{column}`."
generate_rational_lookups lookup_previous from MatrixAssembly.previousPadding literalP
  with_doc "Exact entry of the candidate storage matrix padded with an initial zero block at row `{row}` and column `{column}`."
generate_rational_lookups lookup_current from MatrixAssembly.currentPadding literalP
  with_doc "Exact entry of the candidate storage matrix padded with a terminal zero block at row `{row}` and column `{column}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

/-- The interpolation weights at the two endpoints agree for every block and ordered index pair. -/
@[simp] theorem literalMu_eq_upper (b : Block) (i j : Option (Fin 8)) :
    literalMu b i j = _root_.ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge.literalMu b i j := rfl

generate_rational_lookups lookup_literalQ from literalQ
  with_doc "Exact entry of the candidate supply matrix at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalAction from literalAction
  with_doc "Exact entry of the candidate supply action on the constant modes at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalPrefix from literalPrefix
  with_doc "Exact entry of the signed cumulative action prefix at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalA from literalA
  with_doc "Exact entry of the leading block of the candidate storage matrix at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalT from literalT
  with_doc "Exact entry of the off-diagonal block of the candidate storage matrix at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalW from literalW
  with_doc "Exact entry of the terminal block of the candidate storage matrix at row `{row}` and column `{column}`."
generate_rational_lookups lookup_literalP from literalP
  with_doc "Exact entry of the assembled candidate storage matrix at row `{row}` and column `{column}`."
generate_rational_lookups lookup_descent from literalDescent
  with_doc "Exact entry of the rational descent candidate at row `{row}` and column `{column}`."
generate_rational_lookups lookup_previous from MatrixAssembly.previousPadding literalP
  with_doc "Exact entry of the storage candidate with an initial zero pair at row `{row}` and column `{column}`."
generate_rational_lookups lookup_current from MatrixAssembly.currentPadding literalP
  with_doc "Exact entry of the storage candidate with a terminal zero pair at row `{row}` and column `{column}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge
