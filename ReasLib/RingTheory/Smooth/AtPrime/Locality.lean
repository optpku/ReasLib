/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Smooth.AtPrime

@[expose] public section

/-!
# Locality of Smoothness at a Prime

This leaf relates the Stacks-style principal-open predicate
`Algebra.SmoothAtPrime` to global smoothness without imposing finite
presentation as an ambient assumption.

@stack 00TC
-/

universe u v

namespace Algebra.Smooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.Smooth
