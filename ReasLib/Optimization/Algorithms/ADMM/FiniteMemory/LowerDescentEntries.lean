/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.FinNormalization
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-!
# Rational descent matrix entries at the lower endpoint

This module gives exact entry formulas for the descent matrix and the
factors in its rational decomposition for the lower endpoint of the
memory-eight ADMM certificate. The formulas reduce finite matrix checks
to arithmetic on explicit rational numbers.
-/

@[expose] public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "The rational entry of the lower-endpoint descent matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "The rational entry of the lower-endpoint descent lower factor at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "The rational pivot of the lower-endpoint descent candidate at `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Descent
