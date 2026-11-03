/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Regular.Defs
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extending derivations

Absolute derivations extend uniquely to adic completions and localizations.  A derivation also
extends across a finite-type algebra after multiplying by a sufficiently large power whenever an
away localization identifies the two rings.

@stack 07PE
-/

@[expose] public section

open scoped RightActions

universe u v

namespace Derivation.Extension

variable {R : Type u} [CommRing R]

end Derivation.Extension
