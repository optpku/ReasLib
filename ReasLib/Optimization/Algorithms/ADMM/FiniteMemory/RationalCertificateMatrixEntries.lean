/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-! Exact rational entries of the finite-memory ADMM certificate matrices and
ordered interpolation weights. -/

@[expose] public section

set_option linter.style.longLine false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ADMM.FiniteMemory.Reconstruction.Pilot

generate_rational_lookups lookup_literalQ from literalQ
  with_doc "Exact entry of the rational supply matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalAction from literalAction
  with_doc "Exact entry of the constant-mode action matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalPrefix from literalPrefix
  with_doc "Exact entry of the signed prefix matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalA from literalA
  with_doc "Exact entry of the leading storage block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalT from literalT
  with_doc "Exact entry of the off-diagonal storage block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalW from literalW
  with_doc "Exact entry of the terminal storage block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalP from literalP
  with_doc "Exact entry of the full storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalMuF from literalMu .F
  with_doc "Exact rational `F` interpolation weight for the ordered pair `({row}, {column})`."

generate_rational_lookups lookup_literalMuJ from literalMu .J
  with_doc "Exact rational `J` interpolation weight for the ordered pair `({row}, {column})`."

end ADMM.FiniteMemory.Reconstruction.Pilot

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

generate_rational_lookups lookup_literalQ from literalQ
  with_doc "Exact entry of the rational supply matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalAction from literalAction
  with_doc "Exact entry of the constant-mode action matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalPrefix from literalPrefix
  with_doc "Exact entry of the signed cumulative prefix matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalA from literalA
  with_doc "Exact entry of the leading storage matrix block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalT from literalT
  with_doc "Exact entry of the off-diagonal storage matrix block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalW from literalW
  with_doc "Exact entry of the terminal storage matrix block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalP from literalP
  with_doc "Exact entry of the full storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalMuF from literalMu .F
  with_doc "Exact rational `F` interpolation weight for the ordered pair `({row}, {column})`."

generate_rational_lookups lookup_literalMuJ from literalMu .J
  with_doc "Exact rational `J` interpolation weight for the ordered pair `({row}, {column})`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

generate_rational_lookups lookup_literalQ from literalQ
  with_doc "Exact entry of the rational supply matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalAction from literalAction
  with_doc "Exact entry of the rational supply action matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalPrefix from literalPrefix
  with_doc "Exact entry of the rational signed prefix matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalA from literalA
  with_doc "Exact entry of the leading block of the rational storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalT from literalT
  with_doc "Exact entry of the off-diagonal block of the rational storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalW from literalW
  with_doc "Exact entry of the terminal block of the rational storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalP from literalP
  with_doc "Exact entry of the full rational storage matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalMuF from literalMu .F
  with_doc "Exact rational `F` interpolation weight for the ordered pair `({row}, {column})`."

generate_rational_lookups lookup_literalMuJ from literalMu .J
  with_doc "Exact rational `J` interpolation weight for the ordered pair `({row}, {column})`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

generate_rational_lookups lookup_literalQ from literalQ
  with_doc "Exact entry of the rational supply matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalAction from literalAction
  with_doc "Exact entry of the constant-mode action matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalPrefix from literalPrefix
  with_doc "Exact entry of the signed cumulative prefix matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalA from literalA
  with_doc "Exact entry of the leading storage matrix block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalT from literalT
  with_doc "Exact entry of the off-diagonal storage matrix block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalW from literalW
  with_doc "Exact entry of the terminal storage matrix block at row `{row}` and column `{column}`."

generate_rational_lookups lookup_literalP from literalP
  with_doc "Exact entry of the full storage matrix at row `{row}` and column `{column}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge
