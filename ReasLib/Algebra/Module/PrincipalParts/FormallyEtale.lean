/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.BaseChange
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Formally Étale Base Change for Principal Parts

@stack 0H94

This leaf records the principal-parts comparison under a formally étale scalar
extension.  The comparison map itself is the generic
`PrincipalParts.BaseChange.map` followed by ordinary scalar extension; no
second source-specific map owner is introduced.
-/

@[expose] public section

universe u

open scoped TensorProduct

namespace PrincipalParts.BaseChange.FormallyEtale

section BaseChange

variable {R S S' M : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

end BaseChange

end PrincipalParts.BaseChange.FormallyEtale
