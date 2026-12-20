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
# Rational entries for the affine ADMM descent test

Exact lookup formulas give the entries of the candidate descent matrix,
the triangular factor, and the diagonal pivots for the affine
finite-memory certificate. They allow the matrix factorization to be
checked in rational arithmetic.
-/

@[expose] public section

set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.EndpointLower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact rational entry of the affine descent candidate matrix `candidateK` at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact rational entry of the affine descent candidate lower factor `candidateL` at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational pivot of the affine descent candidate `candidateD` at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.EndpointLower.Descent
