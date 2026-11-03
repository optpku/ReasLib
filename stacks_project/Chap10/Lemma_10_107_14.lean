/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.IsEpi.ModuleCat
import StacksCheckRecall

/-!
# Epimorphisms and restriction of scalars

@stack 08YS
-/

@[expose] public section

open CategoryTheory

universe u v w

section

variable {R S : Type u} [CommRing R] [CommRing S]

/- Lemma 10.107.14 (Stacks `08YS`): a commutative-ring epimorphism is exactly a ring map whose
restriction-of-scalars functor on module categories is fully faithful. -/

end

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/- Algebra-map form, retained as the canonical reusable companion. -/

end
