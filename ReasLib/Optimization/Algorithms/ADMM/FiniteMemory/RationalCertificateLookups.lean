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

/-!
# Exact entry lookups for the pilot ADMM certificate

The lookup lemmas evaluate the pilot candidate matrix, its triangular
factor and its diagonal pivots on the eighteen paired coordinates. Separate lemmas
normalize concrete coordinate expressions produced by expanding finite sums
and enumerating finite indices.
-/

@[expose] public section

set_option maxRecDepth 4096

namespace ADMM.FiniteMemory.Reconstruction.Pilot

-- Each lookup is a definitional equality to an exact candidate literal.
generate_rational_lookups lookupK joined from candidateK
  with_doc "The exact rational entry of the symmetric certificate matrix `K` at row `{row}` and column `{column}`."
generate_rational_lookups lookupL joined from candidateL
  with_doc "The exact rational entry of the lower triangular factor `L` at row `{row}` and column `{column}`."
generate_rational_lookups lookupD joined from candidateD
  with_doc "The exact rational diagonal pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.Pilot
