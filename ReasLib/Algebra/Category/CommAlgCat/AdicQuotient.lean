/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Over
public import ReasLib.RingTheory.AdicAlgebraSystem

/-!
# Adic quotient systems of algebras

The quotient rings `B ⧸ I ^ n B` form a positive inverse system over the
adic quotient system of the base ring, functorially in the algebra `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.PNatInverseSystem

noncomputable section

universe u

namespace CommAlgCat

variable {A : Type u} [CommRing A]

/-- The quotient of an `A`-algebra by the extension of the positive power `I ^ n`. -/
abbrev adicQuotientStage (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] (n : ℕ+) :
    CommRingCat.{u} :=
  CommRingCat.of (B ⧸ (I ^ (n : ℕ)).map (algebraMap A B))

/-- An `A`-algebra homomorphism induces a ring homomorphism on quotients by extended powers. -/
def adicQuotientMap {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (I : Ideal A) (f : B →ₐ[A] C) (n : ℕ+) :
    B ⧸ (I ^ (n : ℕ)).map (algebraMap A B) →+* C ⧸ (I ^ (n : ℕ)).map (algebraMap A C) :=
  Ideal.quotientMap ((I ^ (n : ℕ)).map (algebraMap A C)) f.toRingHom
    (Ideal.map_le_iff_le_comap.mp (le_of_eq
      ((Ideal.map_map (algebraMap A B) f.toRingHom).trans
        (congrArg (fun hom ↦ (I ^ (n : ℕ)).map hom) f.comp_algebraMap))))

end CommAlgCat
