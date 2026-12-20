/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-!
# Rational entries for the affine ADMM storage lower bound

Exact lookup formulas give the entries of the candidate lower-bound
matrix, the triangular factor, and the diagonal pivots for the affine
finite-memory certificate. These are the rational data for the matrix
test that bounds the storage from below.
-/

@[expose] public section

set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.EndpointLower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact rational entry of the affine lower candidate matrix `candidateK` at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact rational entry of the affine lower factor `candidateL` at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational diagonal pivot `candidateD` of the affine lower certificate at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.EndpointLower.Lower
