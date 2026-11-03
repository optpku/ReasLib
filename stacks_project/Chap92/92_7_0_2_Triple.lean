/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import stacks_project.Chap92.Lemma_92_4_1_PolynomialOver

/-!
# The triple polynomial site `C_{C/B/A}`

Objects are pairs of algebra maps `(P ⟶ B, Q ⟶ C)` with `P` a polynomial `A`-algebra and
`Q` a polynomial `P`-algebra. The opposite category is the site `C_{C/B/A}`. The three
forgetful/tensor functors are the covariant forms of `u1`, `u2`, and `u3`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped TensorProduct

noncomputable section

universe u

namespace RingedSite.Cotangent

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- The `P`-algebra structure on `C` induced by an algebra map `P ⟶ B`. -/
@[reducible] def algebraPCOf {P : Type u} [CommRing P] [Algebra A P]
    (toB : P →ₐ[A] B) : Algebra P C :=
  RingHom.toAlgebra ((algebraMap B C).comp toB.toRingHom)

/-- An object of the covariant category of pairs `(P ⟶ B, Q ⟶ C)` with `P` a polynomial
`A`-algebra and `Q` a polynomial `P`-algebra. The opposite of this category is the site
`C_{C/B/A}`. -/
structure PolynomialTriple (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] where
  /-- The source ring `P` of the first algebra map. -/
  P : Type u
  /-- Commutative ring structure on `P`. -/
  commRingP : CommRing P
  /-- The `A`-algebra structure on `P`. -/
  algebraAP : Algebra A P
  /-- The source ring `Q` of the second algebra map. -/
  Q : Type u
  /-- Commutative ring structure on `Q`. -/
  commRingQ : CommRing Q
  /-- The `P`-algebra structure on `Q`. -/
  algebraPQ : Algebra P Q
  /-- `P` is a polynomial `A`-algebra. -/
  isPolynomialP : Algebra.IsPolynomial A P
  /-- `Q` is a polynomial `P`-algebra. -/
  isPolynomialQ : Algebra.IsPolynomial P Q
  /-- The `A`-algebra map `P ⟶ B`. -/
  toB : P →ₐ[A] B
  /-- The `P`-algebra map `Q ⟶ C` over the composite `P ⟶ B ⟶ C`. -/
  toC : @AlgHom P Q C _ _ _ algebraPQ (algebraPCOf toB)

attribute [instance] PolynomialTriple.commRingP PolynomialTriple.commRingQ
  PolynomialTriple.algebraAP PolynomialTriple.algebraPQ
  PolynomialTriple.isPolynomialP PolynomialTriple.isPolynomialQ

namespace PolynomialTriple

variable (A B C) in
/-- Package a pair of polynomial algebra maps `(P ⟶ B, Q ⟶ C)` as a triple. -/
def of {P Q : Type u} [CommRing P] [CommRing Q]
    [Algebra A P] [Algebra P Q]
    [Algebra.IsPolynomial A P] [Algebra.IsPolynomial P Q]
    (toB : P →ₐ[A] B)
    (toC : @AlgHom P Q C _ _ _ _ (algebraPCOf toB)) : PolynomialTriple A B C where
  P := P
  commRingP := inferInstance
  algebraAP := inferInstance
  Q := Q
  commRingQ := inferInstance
  algebraPQ := inferInstance
  isPolynomialP := inferInstance
  isPolynomialQ := inferInstance
  toB := toB
  toC := toC

variable (A B C) in
/-- The standard triple `A[σ] ⟶ B`, `A[σ][τ] ⟶ C` attached to generating maps
`σ → B` and `τ → C`. -/
def ofGenerators (σ τ : Type u) (f : σ → B) (g : τ → C) : PolynomialTriple A B C :=
  let toB := MvPolynomial.aeval f
  { P := MvPolynomial σ A
    commRingP := inferInstance
    algebraAP := inferInstance
    Q := MvPolynomial τ (MvPolynomial σ A)
    commRingQ := inferInstance
    algebraPQ := inferInstance
    isPolynomialP := inferInstance
    isPolynomialQ := inferInstance
    toB := toB
    toC :=
      @MvPolynomial.aeval (MvPolynomial σ A) C τ inferInstance inferInstance
        (algebraPCOf toB) g }

/-- The underlying ring map of the `P`-algebra map `Q ⟶ C`. -/
def toCRingHom (X : PolynomialTriple A B C) : X.Q →+* C :=
  @AlgHom.toRingHom X.P X.Q C _ _ _ X.algebraPQ (algebraPCOf X.toB) X.toC

/-- The `P`-algebra map `Q ⟶ C` over the composite `P ⟶ B ⟶ C`. -/
def toCAlg (X : PolynomialTriple A B C) :
    @AlgHom X.P X.Q C _ _ _ X.algebraPQ (algebraPCOf X.toB) :=
  X.toC

/-- A morphism of triples is a pair of ring maps, the first an `A`-algebra map over `B` and
the second compatible with the tower `P ⟶ P'` and the maps to `C`. -/
structure Hom (X Y : PolynomialTriple A B C) where
  /-- The map of polynomial `A`-algebras on the first factor. -/
  toP : X.P →ₐ[A] Y.P
  /-- The first-factor map lies over `B`. -/
  commB : Y.toB.comp toP = X.toB
  /-- The underlying ring map of polynomial algebras on the second factor. -/
  toQ : X.Q →+* Y.Q
  /-- The second-factor map is equivariant for `P ⟶ P'`. -/
  commP : toQ.comp (algebraMap X.P X.Q) = (algebraMap Y.P Y.Q).comp toP.toRingHom
  /-- The second-factor map lies over `C`. -/
  commC : (toCRingHom Y).comp toQ = toCRingHom X

variable (A B C) in
/-- The opposite of the category of triples, i.e. the site `C_{C/B/A}`. -/
abbrev site := (PolynomialTriple A B C)ᵒᵖ

/-- The `P`-algebra structure on `B` induced by `toB`. -/
@[reducible] def algebraPB (X : PolynomialTriple A B C) : Algebra X.P B :=
  RingHom.toAlgebra X.toB.toRingHom

/-- The `A`-algebra structure on `Q` obtained by restriction of scalars along `A ⟶ P`. -/
@[reducible] def algebraAQ (X : PolynomialTriple A B C) : Algebra A X.Q :=
  RingHom.toAlgebra ((algebraMap X.P X.Q).comp (algebraMap A X.P))

/-- The `P`-algebra structure on `C` induced by `P ⟶ B ⟶ C`. -/
@[reducible] def algebraPC (X : PolynomialTriple A B C) : Algebra X.P C :=
  algebraPCOf X.toB

/-- Package an algebra map from a polynomial source as an object of `PolynomialOver`. -/
def toPolynomialOver {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {P : Type u} [CommRing P] [Algebra R P] [Algebra.IsPolynomial R P]
    (f : P →ₐ[R] S) : Algebra.PolynomialOver R S where
  obj := Over.mk (CommAlgCat.ofHom f)
  property := ‹Algebra.IsPolynomial R P›

/-- The covariant form of `u1`, sending `(P ⟶ B, Q ⟶ C)` to `(P ⟶ B)`. -/
def forgetToBaseObj (X : PolynomialTriple A B C) : Algebra.PolynomialOver A B :=
  toPolynomialOver X.toB

/-- The `P`-algebra structure on a target tensor `Q' ⊗[P'] B` via `P ⟶ B`. -/
@[reducible] def algebraPOnTensorWith (X Y : PolynomialTriple A B C)
    [Algebra Y.P B] [Algebra B (Y.Q ⊗[Y.P] B)] [Algebra X.P B] :
    Algebra X.P (Y.Q ⊗[Y.P] B) :=
  RingHom.toAlgebra ((algebraMap B (Y.Q ⊗[Y.P] B)).comp (algebraMap X.P B))

end PolynomialTriple

end RingedSite.Cotangent
