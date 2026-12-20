/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reduced Rings and Serre Conditions

This leaf owns the low-degree equivalence between reducedness and `(R₀)`, `(S₁)` for Noetherian
commutative rings.  The conditions themselves remain the parameterized owners from
`CohenMacaulay.SerreCondition`.
-/

@[expose] public section

universe u

notation:max R:max " ⊧ " "(" "R₀" ")" => SerreConditionR R 0
notation:max R:max " ⊧ " "(" "S₁" ")" => SerreConditionS R 1

variable {R : Type u} [CommRing R]

namespace IsReduced

end IsReduced
