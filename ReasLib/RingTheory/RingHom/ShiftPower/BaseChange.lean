/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.ShiftPower
public import ReasLib.RingTheory.RingHom.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for shift-power generation

@stack 09EF

This leaf contains the tensor-product transport of shift-power generation. Its
primary API takes the two ring homomorphisms defining the base change.
-/

@[expose] public section

universe u v w

namespace RingHom

namespace ShiftPower

namespace BaseChange

end BaseChange

end ShiftPower

end RingHom
