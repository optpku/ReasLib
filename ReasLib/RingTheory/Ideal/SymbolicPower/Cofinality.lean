/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Ideal.SymbolicPower

/-!
# Symbolic powers, local completeness, and Krull dimension

This module re-exports symbolic powers of prime ideals, obtained by contracting powers from the
localization at the prime. It also re-exports the class of local rings complete for the adic
topology of their maximal ideal and the Krull dimension of a ring defined from chains of primes.
-/

@[expose] public section

universe u

namespace Ideal

end Ideal
