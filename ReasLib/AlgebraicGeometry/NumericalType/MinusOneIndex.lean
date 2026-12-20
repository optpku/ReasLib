/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import ReasLib.LinearAlgebra.Matrix.MulVecOrder
public import Mathlib.Data.Rat.Defs

/-!
# Minus-one indices of numerical types

`NumericalType.IsMinusOneIndex` singles out components of genus zero whose
self-intersection is the negative of their weight. This is the local
condition excluded by numerical minimality.
-/

namespace NumericalType

/-- The property that an index has component genus zero and diagonal entry equal to
the negative of its weight. -/
public structure IsMinusOneIndex {n : ℕ} (componentGenus weight : Fin n → ℕ)
    (intersection : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Prop where
  /-- The component at a `(-1)`-index has genus zero. -/
  genus_eq_zero : componentGenus i = 0
  /-- The diagonal entry at a `(-1)`-index is the negative of its weight. -/
  diag_eq_neg_weight : intersection i i = -(weight i : ℤ)

namespace IsMinusOneIndex

end IsMinusOneIndex

end NumericalType
