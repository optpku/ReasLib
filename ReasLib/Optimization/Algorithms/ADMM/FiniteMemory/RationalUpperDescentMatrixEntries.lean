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

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-! Exact rational matrix and LDL factor entries and pivots for the upper-endpoint
memory-two, memory-six, and memory-eight ADMM descent certificates. -/

@[expose] public section

set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "The exact descent matrix entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "The exact candidate LDL factor entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "The exact candidate LDL pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "The exact descent matrix entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "The exact candidate LDL factor entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "The exact candidate LDL pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "The exact rational descent matrix entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "The exact rational candidate LDL lower-factor entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "The exact candidate LDL pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Descent
