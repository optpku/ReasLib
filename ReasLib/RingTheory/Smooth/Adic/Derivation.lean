/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Smooth.Adic.Lifting
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Extending derivations across adically formally smooth maps

Adic formal smoothness lifts the dual-number map associated to a derivation.  Taking the
square-zero component of that lift extends the derivation to the complete target.

@stack 07PL
-/

@[expose] public section

universe u v

namespace RingHom

end RingHom
