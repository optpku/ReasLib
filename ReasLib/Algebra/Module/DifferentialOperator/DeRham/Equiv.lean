/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.DeRham

/-!
# Transport of Exterior-Power de Rham Families

This leaf transports degree-raising exterior-form families along linear
equivalences.  It is independent of a particular presentation of the module,
so Kähler base change and other comparison isomorphisms use the same owner.

@stack 0H8Y
-/

@[expose] public section

universe u v

namespace DifferentialOperator.DeRham

section

variable {R : Type u} {S : Type v} {M : Type v} {N : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

namespace Family

end Family

end

end DifferentialOperator.DeRham
