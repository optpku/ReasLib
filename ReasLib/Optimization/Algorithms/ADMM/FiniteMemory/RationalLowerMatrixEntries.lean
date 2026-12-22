/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.FinNormalization
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-! Exact rational entries for finite-memory ADMM
certificates with memory length eight, including lower-endpoint matrix entries and pivots
at `187/100` and exact lower-endpoint descent certificate entries. The module also gives
exact matrix entries and diagonal pivots for the lower-endpoint matrix and descent
certificates and the upper-endpoint lower certificate with memory length two. It also gives
the exact entries and pivots of the memory-eight lower certificate at the upper endpoint
`47/25`. -/

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational certificate matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the unit lower factor at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational descent matrix `K` at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the candidate unit lower-triangular factor `L` at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact diagonal pivot `D` of the rational descent certificate at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the memory-two lower-endpoint candidate matrix `K` at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L` at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact candidate diagonal pivot `D` of the memory-two lower-endpoint certificate at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational lower certificate matrix at row `{row}` and column `{column}` for memory-two ADMM at `17/10`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the rational candidate unit lower-triangular LDL factor at row `{row}` and column `{column}` for memory-two ADMM at `17/10`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational candidate LDL pivot at coordinate `{row}` for the lower certificate of memory-two ADMM at `17/10`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact rational candidate matrix entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact rational candidate unit lower triangular factor entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational candidate diagonal pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact rational entry of the certificate matrix `candidateK` at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact rational entry of the unit lower factor `candidateL` at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational diagonal pivot of `candidateD` at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational descent matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the rational LDL lower-factor candidate at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational LDL pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational certificate matrix at row `{row}` and column `{column}` for the lower certificate of memory-eight ADMM at `187/100`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the candidate rational LDL lower factor at row `{row}` and column `{column}` for the lower certificate of memory-eight ADMM at `187/100`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational candidate LDL pivot at coordinate `{row}` for the lower certificate of memory-eight ADMM at `187/100`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the certificate matrix at `47/25`, at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the candidate lower factor at `47/25`, at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact diagonal pivot at coordinate `{row}` for the rational certificate at `47/25`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the rational candidate unit lower triangular LDL factor at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational candidate LDL diagonal pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower
