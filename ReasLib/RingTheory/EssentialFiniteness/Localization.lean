/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.EssentialFiniteness.BaseChange

/-!
# Essential Finite Presentation After Source Localization

This leaf owns the change-of-base result for an essentially finitely presented
algebra when its source ring is localized.
-/

@[expose] public section

universe u v w

namespace Algebra.EssFinitePresentation

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

end Algebra.EssFinitePresentation
