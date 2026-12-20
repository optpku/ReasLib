/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# Finite locally free ring homomorphisms of constant rank

For a homomorphism `f : A →+* B` of commutative rings,
`RingHom.FiniteLocallyFreeOfRank f r` uses the `A`-module structure on `B` induced by
`f`. It requires a cover of `Spec A` by standard opens on each of which the localized
module is isomorphic to the free module of rank `r`.
-/

@[expose] public section

universe u v

namespace RingHom

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- A ring morphism `f : A →+* B` is finite locally free of rank `r` if `B` is finite
locally free of rank `r` as an `A`-module along `f`. -/
def FiniteLocallyFreeOfRank (f : A →+* B) (r : ℕ) : Prop :=
  -- Local instance justification (noncanonical choice): the algebra is induced by the given ring hom.
  let _ : Algebra A B := f.toAlgebra
  Module.FiniteLocallyFreeOfRank A B r

end RingHom
