/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Operator.Compact
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Compact operators induced by finite matrices

A finite rectangular matrix over an `RCLike` field induces a compact
continuous linear map between the corresponding Euclidean spaces.
The proof applies the compactness criterion for operators with
finite-dimensional range.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 2.
-/

public section

universe u v x

namespace Matrix

set_option linter.unusedFintypeInType false in
/-- A finite rectangular matrix over an `RCLike` field induces a compact continuous linear
map between the corresponding Euclidean spaces. -/
theorem isCompactOperator_toEuclideanLin
    {𝕜 : Type u} {m : Type v} {n : Type x} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    IsCompactOperator A.toEuclideanLin.toContinuousLinearMap := by
  let K := A.toEuclideanLin.toContinuousLinearMap
  have h_range_fin : FiniteDimensional 𝕜 K.range := inferInstance
  have h_compact : LocallyCompactSpace 𝕜 :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℝ 𝕜
  exact @ContinuousLinearMap.isCompactOperator_of_finiteDimensional_range
    𝕜 _ _ _ _ h_compact _ _ _ _ K h_range_fin

end Matrix
