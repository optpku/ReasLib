/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Objects
public import ReasLib.RingTheory.RingHom.IndEtale.Composition

/-!
# Transport of algebras along a base ring equivalence

A ring equivalence `e : R ≃+* S` gives an `S)-algebra structure on an
`R)-algebra by precomposing its structure map with `e.symm`. An algebra
homomorphism over `R` then gives an algebra homomorphism over `S` between
the transported algebras, with the same underlying ring homomorphism.
-/

@[expose] public section

open CategoryTheory
noncomputable section
universe u

namespace CommAlgCat.IndEtale

/-- Transport the `R`-algebra structure along a ring equivalence `R ≃+* S`. -/
@[reducible]
def algebraCompRingEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (A : Type u) [CommRing A] [Algebra R A] : Algebra S A :=
  ((algebraMap R A).comp e.symm.toRingHom).toAlgebra

/-- The structure map of `algebraCompRingEquiv` is `algebraMap R A` after `e.symm`. -/
theorem algebraCompRingEquiv_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (A : Type u) [CommRing A] [Algebra R A] :
    @algebraMap S A _ _ (algebraCompRingEquiv e A) =
      (algebraMap R A).comp e.symm.toRingHom := rfl

/-- An `R`-algebra map remains an `S`-algebra map after `algebraCompRingEquiv`. -/
def reindexAlgHom {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) :
    @AlgHom S A B _ _ _ (algebraCompRingEquiv e A) (algebraCompRingEquiv e B) :=
  @AlgHom.mk S A B _ _ _ (algebraCompRingEquiv e A) (algebraCompRingEquiv e B)
    f.toRingHom (fun s ↦ f.commutes (e.symm s))

end CommAlgCat.IndEtale

