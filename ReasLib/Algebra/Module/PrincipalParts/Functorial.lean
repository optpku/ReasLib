/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.Basic
public import Mathlib.Algebra.Algebra.RestrictScalars

/-!
# Functoriality of Principal Parts

This leaf owns the covariant module functoriality of principal parts for a
fixed commutative algebra `R → S`.  Base change of the rings belongs in the
separate `PrincipalParts.BaseChange` namespace.

@stack 09CN
-/

@[expose] public section

universe u

noncomputable section

namespace PrincipalParts

variable {R S M N P : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

section Identity

end Identity

section Composition

variable [AddCommGroup P] [Module S P] [Module R P] [IsScalarTower R S P]

end Composition

end PrincipalParts

end
