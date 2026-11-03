/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.Basic
public import ReasLib.Algebra.Module.DifferentialOperator.Restrict
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base Change for Principal Parts

This leaf owns the module-level map on principal-parts modules induced by a
commutative square of commutative rings and a linear map of modules.  The map
is defined through the representing property of principal parts, so clients do
not need to expose a particular quotient presentation.

@stack 09CP
-/

@[expose] public section

universe u

noncomputable section

namespace PrincipalParts.BaseChange

section Map

variable {A B A' B' : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
variable [Algebra A B] [Algebra A A'] [Algebra A B'] [Algebra A' B'] [Algebra B B']
variable [IsScalarTower A B B'] [IsScalarTower A A' B']

variable {M M' : Type u}
variable [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
variable [AddCommGroup M'] [Module B' M'] [Module A M'] [Module A' M'] [Module B M']
variable [IsScalarTower A' B' M'] [IsScalarTower B B' M'] [IsScalarTower A A' M']

namespace Internal

/-- The target universal differential, regarded as an `A`-linear map through `A → A'`. -/
def targetMap (k : ℕ) :
    M' →ₗ[A] PrincipalParts.module A' B' M' k :=
  (PrincipalParts.universalDifferential (R := A') (S := B') (M := M') k).restrictScalars A

end Internal

namespace Internal

end Internal

end Map

section Identity

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

end Identity

section Composition

variable {A B A' B' A'' B'' : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [CommRing A''] [CommRing B'']
variable [Algebra A B] [Algebra A A'] [Algebra A B'] [Algebra A' B'] [Algebra B B']
variable [Algebra A' A''] [Algebra B' B''] [Algebra A' B''] [Algebra A'' B'']
variable [Algebra A A''] [Algebra A B''] [Algebra B B'']
variable [IsScalarTower A B B'] [IsScalarTower A A' B']
variable [IsScalarTower A' B' B''] [IsScalarTower A' A'' B'']
variable [IsScalarTower B B' B'']
variable [IsScalarTower A B B''] [IsScalarTower A A'' B'']

variable {M M' M'' : Type u}
variable [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
variable [AddCommGroup M'] [Module B' M'] [Module A M'] [Module A' M'] [Module B M']
variable [IsScalarTower A' B' M'] [IsScalarTower B B' M'] [IsScalarTower A A' M']
variable [AddCommGroup M''] [Module B'' M''] [Module A M''] [Module A' M''] [Module A'' M'']
variable [Module B' M''] [Module B M'']
variable [IsScalarTower B B' M'']
variable [IsScalarTower A'' B'' M''] [IsScalarTower B' B'' M''] [IsScalarTower B B'' M'']
variable [IsScalarTower A A'' M''] [IsScalarTower A' A'' M'']

end Composition

end PrincipalParts.BaseChange

end
