/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.ExteriorPower.RestrictScalars
public import ReasLib.LinearAlgebra.TensorPower.Insertion.Exterior

/-!
# Exterior-power presentations under restriction of scalars

The kernel is expressed as the inverse image of the intrinsic repeated-entry
relations in the target tensor power.  The input map is arbitrary; the
scalar-tower comparison is the identity-map specialization.

@stack 0H1C
-/

@[expose] public section

open scoped TensorProduct

namespace exteriorPower

universe uR uS uM uN

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]

namespace RestrictScalars

section Bundled

variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module S N]

end Bundled

end RestrictScalars

end exteriorPower
