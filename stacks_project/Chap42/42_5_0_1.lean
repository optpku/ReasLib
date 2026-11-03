/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.RingTheory.LocalRing.TameSymbol.Factorization
import StacksCheckRecall

universe u v

open IsLocalRing
open scoped BigOperators

section

variable {A : Type u} {B : Type v}
variable [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable [CommRing B] [Algebra A B] [Module.Finite A B]
variable {a₁ a₂ : A}

/- 42.5.0.1: the factorization-dependent tame-symbol candidate is the product of the
residue-field norms of the signed local unit terms, weighted by the principal-quotient lengths. -/

end
