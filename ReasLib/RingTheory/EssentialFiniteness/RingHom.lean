/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.EssentialFiniteness.BaseChange
public import ReasLib.RingTheory.EssentialFiniteness.Presentation

/-!
# Ring-Homomorphism API for Essential Finite Presentation

This module exposes composition and base-change stability in the canonical
`RingHom.EssFinitePresentation` namespace.
-/

@[expose] public section

universe u v w

namespace RingHom.EssFinitePresentation

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

end RingHom.EssFinitePresentation
