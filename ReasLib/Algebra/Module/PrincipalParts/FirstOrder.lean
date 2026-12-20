/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The First Principal-Parts Sequence

This leaf owns the first-order principal-parts sequence of a module over a
commutative algebra.  Its maps are defined from the universal first-order
class and the universal property of Kaehler differentials; exactness is a
theorem about those canonical data.

@stack 09CN
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory KaehlerDifferential
namespace PrincipalParts.FirstOrder

section Core

variable {R S M : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- The universal class `m ↦ [m]` in the first principal-parts module. -/
abbrev universalClass (m : M) : PrincipalParts.module R S M 1 :=
  universalDifferential (R := R) (S := S) (M := M) 1 m

end Core

section Functoriality

variable {R S M N : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

end Functoriality

end PrincipalParts.FirstOrder
