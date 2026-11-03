/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.MinusOneIndex

@[expose] public section

namespace NumericalType

#check (NumericalType.IsMinusOneIndex :
  ∀ {n : ℕ}, (Fin n → ℕ) → (Fin n → ℕ) → Matrix (Fin n) (Fin n) ℤ → Fin n → Prop)

end NumericalType
