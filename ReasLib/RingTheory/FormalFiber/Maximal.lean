/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.FormalFiber.FieldProperty.Laws

@[expose] public section

/-!
# Detecting P-rings at maximal ideals

The maximal-local criterion uses exactly regular-fiber ascent and faithfully flat descent.  It is
kept separate from the definition of a `P`-ring so consumers do not acquire unused law assumptions.

@stack 0BIU
-/

universe u

namespace IsPRing

end IsPRing
