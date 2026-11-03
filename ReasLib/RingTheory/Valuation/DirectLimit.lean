/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Domain
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed colimits of valuation rings

This leaf owns the pre-valuation-ring and valuation-ring structures on a
directed ring colimit.  The pre-valuation-ring construction does not need
directed-system coherence; the valuation-ring structure combines it with the
neutral domain API.

@stack 0AS4
-/

@[expose] public section

universe u v

namespace Ring.DirectLimit

section PreValuationRing

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
variable (A : I → Type u) [∀ i, CommRing (A i)] [∀ i, PreValuationRing (A i)]
variable (φ : ∀ i j, i ≤ j → A i →+* A j)

end PreValuationRing

section ValuationRing

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
variable (A : I → Type u) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
variable [∀ i, PreValuationRing (A i)]
variable (φ : ∀ i j, i ≤ j → A i →+* A j) [DirectedSystem A (φ · · ·)]

end ValuationRing

end Ring.DirectLimit
