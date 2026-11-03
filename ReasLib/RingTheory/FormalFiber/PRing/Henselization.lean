/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization

@[expose] public section

/-!
# P-rings under Henselization

@stack 0C36

These statements use the intrinsic owners for arbitrary chosen henselizations and strict
henselizations.  The target stays in the source universe because the current generic `P`-ring
machine is same-universe.
-/

universe u

namespace IsHenselizationOf

end IsHenselizationOf

namespace IsStrictHenselizationOf

end IsStrictHenselizationOf
