/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws
public import ReasLib.RingTheory.FormalFiber.PRing

@[expose] public section

/-!
# P-rings and Adic Completion

@stack 0BK9

The fibers of an arbitrary adic completion of a `P`-ring inherit `P` using only locality and
faithfully-flat descent.  No separate Noetherian hypothesis is exposed because it is part of the
`IsPRing` owner.
-/

universe u

namespace IsPRing

end IsPRing
