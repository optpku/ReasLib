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

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseFourInterpolationWeights
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCaseFourInterpolationWeights
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-! Exact entries of the Case Four weights shared by the pilot and the lower endpoint. -/

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.InterpolationWeights

generate_rational_lookups lookup_literalMuF from literalMu .F
  with_doc "Exact rational `F` interpolation weight for the ordered pair `({row}, {column})`."

generate_rational_lookups lookup_literalMuJ from literalMu .J
  with_doc "Exact rational `J` interpolation weight for the ordered pair `({row}, {column})`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.InterpolationWeights
