/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Algebra maps between quotients by extended ideals

An algebra homomorphism induces a homomorphism over the quotient of the base
ring between the quotients by an extended ideal.
-/

@[expose] public section

universe u v w x

namespace Ideal.Quotient

variable {A : Type u} [CommRing A]

/-- An `A`-algebra homomorphism induces an `A ⧸ a`-algebra homomorphism between
quotients by the extension of `a`. -/
def mapAlgHom (a : Ideal A) {B : Type v} {B' : Type w}
    [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] (f : B →ₐ[A] B') :
    B ⧸ a.map (algebraMap A B) →ₐ[A ⧸ a] B' ⧸ a.map (algebraMap A B') where
  toRingHom :=
    Ideal.quotientMap (a.map (algebraMap A B')) f.toRingHom
      (Ideal.map_le_iff_le_comap.mp (le_of_eq
        ((Ideal.map_map (algebraMap A B) f.toRingHom).trans
          (congrArg (fun hom ↦ a.map hom) f.comp_algebraMap))))
  commutes' := by
    intro r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact congrArg (Ideal.Quotient.mk (a.map (algebraMap A B'))) (f.commutes r)

end Ideal.Quotient
