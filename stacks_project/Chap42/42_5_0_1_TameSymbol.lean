/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.Finite
public import ReasLib.RingTheory.LocalRing.TameSymbol.Factorization

universe u v

open IsLocalRing
open scoped BigOperators

section

variable {A : Type u} {B : Type v}
variable [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable [CommRing B] [Algebra A B] [Module.Finite A B]
variable {a₁ a₂ : A}

/- The compatibility import exposes the complete explicit norm-product formula. -/

end
