/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.SVD.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.UTV.Details

/-!
# UTV Strategy Core

Rectangular UTV descent uses the SVD head-tail step for nonempty row and column
index types. Two unitary factors isolate the minimum row and column with a
nonnegative real head entry, leaving the lower-right block for recursion.
-/

universe u

namespace MatDecompFormal.Instances

open MatDecompFormal.Framework

/-- For every complex matrix indexed by the nonempty finite ordered types `m` and `n`,
a UTV similarity oracle supplies square unitary factors `U` and `V` such that
`Uᴴ * A * V` has a nonnegative real head entry and vanishing off-diagonal head blocks. -/
abbrev UTVSimilarityOracle
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n] :=
  SVDSimilarityOracle m n

/-- Use the left and right unitary factors of an SVD block-ready oracle as the
UTV descent oracle, preserving the factors for every input matrix. -/
noncomputable def utvSimilarityOracleOfSVDBlockReady
    (m n : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
    [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n]
    (oracle : SVDBlockReadyOracle m n) :
    UTVSimilarityOracle m n :=
  svdSimilarityOracleOfBlockReady m n oracle

/-- Rectangular UTV descent from a family of oracles for nonempty row and column
index types. The strategy applies the two-sided unitary transform and recurses
on the lower-right block, where the minimum of the two dimensions decreases. -/
noncomputable def utv_strategy_core
    (oracle :
      ∀ {m n : Type u} [Fintype m] [DecidableEq m] [LinearOrder m] [Nonempty m]
        [Fintype n] [DecidableEq n] [LinearOrder n] [Nonempty n],
        UTVSimilarityOracle m n) :
    RectStrategyCore ℂ :=
  svd_strategy_core oracle

end MatDecompFormal.Instances
