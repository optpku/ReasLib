/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.Topology.Inseparable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Prime localization from a unique prime above the base

This leaf identifies localization at a base prime with localization at the
unique prime above it, under either going up or the corresponding going-down
uniqueness hypothesis.

@stack 00EA
-/

@[expose] public section

universe u v

namespace IsLocalization.AtPrime

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {p : Ideal R} [p.IsPrime] {q : Ideal S} [q.IsPrime] [q.LiesOver p]

end IsLocalization.AtPrime
