/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Normal.Ring

/-!
# Adic completion and normal rings

This module re-exports the adic completion algebra API and the theory of normal rings,
whose localizations at prime ideals are integrally closed domains. It also re-exports
the definitions for module and algebra finiteness and the cross-reference attribute.
-/

@[expose] public section

universe u v w

namespace IsNormalRing

end IsNormalRing
