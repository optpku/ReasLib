/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.FirstOrder
public import ReasLib.Algebra.Module.PrincipalParts.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# First Principal Parts and Kähler Differentials

This leaf derives the first-principal-parts decomposition from the generic
first-order differential-operator splitting and the representing equivalence.
It deliberately keeps the decomposition separate from the first-principal-parts
short-exact-sequence API.

@stack 09CM
-/

@[expose] public section

universe u

noncomputable section

open KaehlerDifferential
namespace PrincipalParts.FirstOrder

section Representation

variable {R S M : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M]
variable [IsScalarTower R S M]

end Representation

section Decomposition

variable {R S : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]

end Decomposition

section Naturality

variable {R S M M' : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M]
variable [IsScalarTower R S M]
variable [AddCommGroup M'] [Module S M'] [Module R M']
variable [IsScalarTower R S M']

end Naturality

end PrincipalParts.FirstOrder
