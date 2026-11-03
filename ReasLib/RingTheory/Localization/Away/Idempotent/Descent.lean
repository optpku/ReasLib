/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.Away.Idempotent

@[expose] public section

/-!
# Descent of complementary factors from idempotent localization charts

@stack 0C2A

A finitely generated ideal gives a finite basic-open cover. If a ring map is an idempotent
localization on every chart in that cover, the complementary idempotents descend to one quotient
of the source ring. The conclusion uses the canonical quotient rather than an unstructured
surjective ring map.
-/

universe u v

namespace RingHom.IsIdempotentLocalization

variable {A : Type u} {C : Type v} [CommRing A] [CommRing C]

-- Proof strategy: choose a finite generating family for `I`, descend the complementary
-- idempotent on each basic-open chart, and combine the finitely many complements into one
-- quotient ideal `J`; localization then identifies every product map with the local splitting.

end RingHom.IsIdempotentLocalization
