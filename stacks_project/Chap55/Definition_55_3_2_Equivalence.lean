/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.Equivalence

#check (NumericalType.IsRelabeling :
  ∀ T T' : NumericalType, (Fin T.n ≃ Fin T'.n) → Prop)
#check NumericalType.IsRelabeling.of

#check (NumericalType.Equivalent : NumericalType → NumericalType → Prop)

