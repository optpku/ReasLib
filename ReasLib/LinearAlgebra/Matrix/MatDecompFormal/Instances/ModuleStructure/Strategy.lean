/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.ModuleStructure.Details
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Smith.Strategy

/-!
# PID Module Structure Strategy

The presentation-matrix module-structure descent uses the same rectangular
Smith step: isolate one Smith pivot, recurse on the lower-right presentation
matrix, and lift the tail decomposition by adding the cyclic/free summand
encoded by the pivot.
-/

universe u v

namespace MatDecompFormal.Instances

open MatDecompFormal.Framework

/-- For each presentation matrix `A`, the Smith step oracle selects invertible matrices
`P` and `Q` such that `P * A * Q` has an isolated head pivot dividing every tail entry. -/
abbrev ModuleStructureStepOracle
    (R : Type v) [CommSemiring R]
    (rel gen : Type u) [Fintype rel] [DecidableEq rel] [LinearOrder rel] [Nonempty rel]
    [Fintype gen] [DecidableEq gen] [LinearOrder gen] [Nonempty gen] :=
  SmithStepOracle R rel gen

/-- The rectangular strategy core for head-tail recursion on presentation matrices.
The supplied family of Smith step oracles isolates a pivot at each nonempty shape,
and the core reduces the transformed matrix to its lower-right block. -/
noncomputable def moduleStructure_strategy_core
    (R : Type v) [CommSemiring R]
    (oracle :
      ∀ {rel gen : Type u} [Fintype rel] [DecidableEq rel] [LinearOrder rel]
        [Nonempty rel] [Fintype gen] [DecidableEq gen] [LinearOrder gen]
        [Nonempty gen],
        ModuleStructureStepOracle R rel gen) :
    RectStrategyCore R :=
  smith_strategy_core R oracle

end MatDecompFormal.Instances
