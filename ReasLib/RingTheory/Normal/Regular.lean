/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Regular
public import ReasLib.RingTheory.Normal.Serre
public import ReasLib.RingTheory.RegularLocalRing.SerreCondition
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Normality of regular rings

Regularity supplies Serre's condition `(R₁)`, while the Cohen--Macaulay
property of regular rings supplies `(S₂)`.  Serre's criterion therefore gives
normality.

@stack 0567
-/

universe u

namespace IsRegularRing

variable {R : Type u} [CommRing R]

end IsRegularRing
