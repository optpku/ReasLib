/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ring-hom finite presentation from algebra finiteness

This leaf records the restriction-of-scalars bridge that is often needed when
an argument is stated with an `R`-algebra map but a downstream localization
criterion consumes the underlying map as a homomorphism of rings.
-/

@[expose] public section

universe u v w

namespace RingHom.FinitePresentation

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]

end RingHom.FinitePresentation
