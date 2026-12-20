/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Standard étale ring homomorphisms

`RingHom.IsStandardEtale` expresses standard étaleness for a homomorphism `R →+* S` of
commutative rings using the `R`-algebra structure on `S` induced by the map. The target then
admits an `R`-algebra presentation as a localization of `R[X] / (f)` at the image of a
polynomial `g`, where `f` is monic and its formal derivative becomes a unit in the localization.
-/

@[expose] public section

universe u v

namespace RingHom

/-- A ring homomorphism is standard étale if its target is a standard étale
algebra for the algebra structure induced by that homomorphism. -/
def IsStandardEtale {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (hom : R →+* S) : Prop :=
  @Algebra.IsStandardEtale R S _ _ hom.toAlgebra

end RingHom
