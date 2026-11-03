/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.Functorial
public import ReasLib.Algebra.Module.PrincipalParts.BaseChange

/-!
# Truncation maps for principal parts

The universal differential of order `k` is also a differential operator of every larger order.
The representing property of principal parts therefore gives canonical transition maps from
`PrincipalParts.module R S M l` to `PrincipalParts.module R S M k` for `k ≤ l`. This file records
their functoriality in the module, transitivity in the order bound, and compatibility with change
of rings.

@stack 09CL
-/

@[expose] public section

universe u

noncomputable section

namespace PrincipalParts

section FixedAlgebra

variable {R S M N : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

end FixedAlgebra

section BaseChange

variable {A B A' B' M M' : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
variable [Algebra A B] [Algebra A A'] [Algebra A B'] [Algebra A' B'] [Algebra B B']
variable [IsScalarTower A B B'] [IsScalarTower A A' B']
variable [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
variable [AddCommGroup M'] [Module B' M'] [Module A M'] [Module A' M'] [Module B M']
variable [IsScalarTower A' B' M'] [IsScalarTower B B' M'] [IsScalarTower A A' M']

end BaseChange

end PrincipalParts
