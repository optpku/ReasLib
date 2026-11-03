/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.TameSymbol.Factorization

@[expose] public section

universe u v w

namespace TameSymbol.Factorization

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable [CommRing B] [Algebra A B] [Module.Finite A B]
variable [CommRing C] [Algebra A C] [Module.Finite A C]
variable {a₁ a₂ : A}

end TameSymbol.Factorization
