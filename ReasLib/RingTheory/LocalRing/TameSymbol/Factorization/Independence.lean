/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.TameSymbol.Factorization

/-!
# Tame symbols from local factorizations

This module re-exports the data of chosen factorizations of two nonzerodivisors
at the maximal ideals of a finite algebra over a one-dimensional Noetherian local ring.
It also exports the associated tame-symbol candidate, a product of residue-field norms
of signed local terms raised to powers given by lengths of local quotients.
-/

@[expose] public section

universe u v w

namespace TameSymbol.Factorization

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable [CommRing B] [Algebra A B] [Module.Finite A B]
variable [CommRing C] [Algebra A C] [Module.Finite A C]
variable {a₁ a₂ : A}

end TameSymbol.Factorization
