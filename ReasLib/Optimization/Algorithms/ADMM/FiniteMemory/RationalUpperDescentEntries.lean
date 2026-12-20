/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-! Exact rational entries of the upper-endpoint descent matrix and its candidate
lower factor and pivots for the finite-memory ADMM certificate. -/

@[expose] public section

set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the upper-endpoint descent matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the upper-endpoint candidate lower factor at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational pivot at coordinate `{row}` in the upper-endpoint descent certificate."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.Descent
