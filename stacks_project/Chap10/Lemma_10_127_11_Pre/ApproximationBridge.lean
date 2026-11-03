/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_127_11_Pre
public import stacks_project.Chap10.Lemma_10_127_9.ApproximationBridge
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Tail.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Prime-localization transitions on approximation tails

@stack 00QX

The neutral approximation API owns restriction of base-change properties to a
cofinal tail.  This leaf keeps only the source-facing bridge needed by the
Chapter 10 module construction.
-/

@[expose] public section

universe u v

namespace DirectedLocalHomApproximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

end DirectedLocalHomApproximation

