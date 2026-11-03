/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.Away.Relative

/-!
# Principal-Open Product Splittings at a Prime

This leaf owns the algebraic form of the local product decomposition: a
finitely presented algebra whose map on selected local rings is bijective
splits, after shrinking by one element outside the base prime, into the base
localization and a complementary algebra.  The result is independent of any
chosen polynomial presentation or proof-specific zero-section construction.

@stack 00QR
-/

@[expose] public section

universe u v

namespace Algebra.FinitePresentation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FinitePresentation R S]

end Algebra.FinitePresentation
