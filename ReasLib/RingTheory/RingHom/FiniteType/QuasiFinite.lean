/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.RingHom.FiniteType
public import ReasLib.RingTheory.QuasiFinite.FiniteType

/-!
# Finite-type quasi-finite ring homomorphisms

This module defines the conjunction of finite type and finite-fibre
quasi-finiteness for commutative-ring homomorphisms and records its locality.
-/

@[expose] public section

namespace RingHom.FiniteType

/-- A ring homomorphism is finite-type quasi-finite when it is of finite type
and quasi-finite in the finite-fibre sense. -/
def QuasiFinite {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  f.FiniteType ∧ f.QuasiFinite

namespace QuasiFinite

variable {R S : Type*} [CommRing R] [CommRing S]

end QuasiFinite

end RingHom.FiniteType
