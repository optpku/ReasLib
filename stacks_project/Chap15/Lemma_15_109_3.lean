/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Localization.Away.Idempotent.Descent
import StacksCheckRecall

/-!
# Lemma 15.109.3

@stack 0C2A
-/

@[expose] public section

universe u v

variable {A : Type u} {C : Type v} [CommRing A] [CommRing C]

/-! # Lemma 15.109.3: descent of complementary idempotent factors -/

/- Lemma 15.109.3, tag `0C2A`: idempotent localizations on the basic-open charts of a finitely
generated ideal admit one global quotient complement. -/

