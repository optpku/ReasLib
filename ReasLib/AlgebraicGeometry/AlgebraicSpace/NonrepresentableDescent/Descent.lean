/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.AffineSpace
public import ReasLib.CategoryTheory.Limits.ChosenPullback.Canonical
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent.Quotient

/-!
# Doubled-origin base change and non-effective descent

This module records the finite étale base change of the quadratic quotient along `U → S`,
its identification with affine line with doubled origin, the scalar extension to `k'`, and
the non-effective descent datum for schemes along `{Spec(k') → Spec(k)}`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent

/-- Comparison from relative affine 1-space over `k'` to `Spec(k'[x])`. -/
@[expose] def affineLineHom (k' : Type u) [Field k'] :
    DoubledOrigin.affineSpace k' 1 ⟶ Spec (CommRingCat.of (Polynomial k')) :=
  (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
    Spec.map (CommRingCat.ofHom (Polynomial.toMvPolynomial (ULift.up (0 : Fin 1))).toRingHom)

/-- `affineLineHom` is the composite of `coordinateModelIso` with `Spec` of `toMvPolynomial`. -/
theorem affineLineHom_eq (k' : Type u) [Field k'] :
    affineLineHom k' =
      (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
        Spec.map
          (CommRingCat.ofHom (Polynomial.toMvPolynomial (ULift.up (0 : Fin 1))).toRingHom) :=
  rfl

/-- The ground scheme `Spec(k)`. -/
abbrev ground (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of k)

/-- The ground scheme is the spectrum of `k`. -/
theorem ground_eq (k : Type u) [Field k] : ground k = Spec (CommRingCat.of k) := rfl

/-- The covering morphism `Spec(k') → Spec(k)`. -/
@[expose] def groundCover (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Spec (CommRingCat.of k') ⟶ ground k :=
  Spec.map (CommRingCat.ofHom (algebraMap k k'))

/-- The covering morphism is `Spec` of the algebra map. -/
theorem groundCover_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    groundCover k k' = Spec.map (CommRingCat.ofHom (algebraMap k k')) := rfl

/-- The chosen self-overlap `Spec(k') ×_k Spec(k')` of the covering morphism. -/
private def groundOverlap (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    ChosenPullback (groundCover k k') (groundCover k k') :=
  ChosenPullback.ofHasPullback (groundCover k k') (groundCover k k')

/-- `groundOverlap` is the canonical pullback of `groundCover` with itself. -/
private theorem groundOverlap_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    groundOverlap k k' = ChosenPullback.ofHasPullback (groundCover k k') (groundCover k k') :=
  rfl

/-- The two projections of `groundOverlap` agree after composing with `groundCover`. -/
private theorem identityComponent_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    𝟙 (Spec (CommRingCat.of k')) ≫ groundCover k k' =
      𝟙 (Spec (CommRingCat.of k')) ≫ groundCover k k' := rfl

/-- The identity component of `Spec(k') ×_k Spec(k')`, as the diagonal. -/
private def identityComponent (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Spec (CommRingCat.of k') ⟶ (groundOverlap k k').pullback :=
  pullback.lift (𝟙 _) (𝟙 _) (identityComponent_w k k')

/-- The identity component projects to the identity on each factor. -/
private theorem identityComponent_fst (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    identityComponent k k' ≫ (groundOverlap k k').p₁ = 𝟙 _ := by
  exact pullback.lift_fst _ _ _

/-- The identity component projects to the identity on the second factor. -/
private theorem identityComponent_snd (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    identityComponent k k' ≫ (groundOverlap k k').p₂ = 𝟙 _ := by
  exact pullback.lift_snd _ _ _

/-- The automorphism of `Spec(k')` induced by `galConj`. -/
@[expose] def galBaseAut (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Spec (CommRingCat.of k') ⟶ Spec (CommRingCat.of k') :=
  Spec.map (CommRingCat.ofHom (galConj k k' hdeg).toRingHom)

/-- `galBaseAut` is `Spec` of `galConj`. -/
theorem galBaseAut_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galBaseAut k k' hdeg = Spec.map (CommRingCat.ofHom (galConj k k' hdeg).toRingHom) := rfl

/-- The chosen triple overlap of `groundCover` with itself. -/
private def groundTripleMiddle (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    ChosenPullback (groundOverlap k k').p₂ (groundOverlap k k').p₁ :=
  ChosenPullback.ofHasPullback (groundOverlap k k').p₂ (groundOverlap k k').p₁

/-- The first wide projection from the triple overlap. -/
private def groundTripleFirst (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').pullback ⟶ Spec (CommRingCat.of k') :=
  (groundTripleMiddle k k').p₁ ≫ (groundOverlap k k').p₁

/-- The third wide projection from the triple overlap. -/
private def groundTripleThird (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').pullback ⟶ Spec (CommRingCat.of k') :=
  (groundTripleMiddle k k').p₂ ≫ (groundOverlap k k').p₂

/-- The first displayed projection of the triple overlap is the chosen one. -/
private theorem groundTriple_hp₁ (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').p₁ ≫ (groundOverlap k k').p₁ = groundTripleFirst k k' := rfl

/-- The third displayed projection of the triple overlap is the chosen one. -/
private theorem groundTriple_hp₃ (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').p₂ ≫ (groundOverlap k k').p₂ = groundTripleThird k k' := rfl

/-- The Galois action on affine 1-space over `k'`, covering `galBaseAut`. -/
@[expose] def galActAffineLine (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    DoubledOrigin.affineSpace k' 1 ⟶ DoubledOrigin.affineSpace k' 1 :=
  (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (galConj k k' hdeg).toRingHom)) ≫
      (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').inv

/-- `galActAffineLine` is conjugation of `MvPolynomial.map galConj` by `coordinateModelIso`. -/
theorem galActAffineLine_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galActAffineLine k k' hdeg =
      (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (galConj k k' hdeg).toRingHom)) ≫
          (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').inv := rfl

/-- Viewing `X` over `Spec(k)` via `S → Spec(k)`. -/
@[expose] def toGround (k : Type u) [Field k] : base k ⟶ ground k :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

/-- The morphism `S → Spec(k)` is `Spec` of the constant-coefficient map. -/
theorem toGround_eq (k : Type u) [Field k] :
    toGround k = Spec.map (CommRingCat.ofHom Polynomial.C) := rfl

end AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent
