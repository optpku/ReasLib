/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Adjugates and row partitions

This leaf isolates the matrix identities behind the row-partitioned determinant
trick. Two primitive statements are paired with their canonical `toRows`
views. All use arbitrary finite column indices; the lower row family has no
finiteness or decidable-equality requirement.
-/

@[expose] public section

universe u v w

namespace Matrix

variable {R : Type u} [CommRing R]
variable {ι : Type v} {κ : Type w} [Fintype ι] [DecidableEq ι]

end Matrix
