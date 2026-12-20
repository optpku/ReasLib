/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ValuationRing
public import ReasLib.RingTheory.Valuation.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver

/-!
# Existence part of the valuative criterion for scheme presheaves

A functor `F : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)` satisfies the existence part
of the valuative criterion when every solid valuative square admits a
dominating extension of valuation rings together with an `F`-point over the
extended valuation ring restricting to the given generic point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SchemeOver

/-- The morphism `Spec(K) ⟶ Spec(R)` in `Over S` induced by `algebraMap R K`. -/
def specAlgebraMapOver {S : Scheme.{u}} (R K : Type u) [CommRing R] [CommRing K]
    [Algebra R K] (structureHom : Spec (.of R) ⟶ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ structureHom) ⟶
      Over.mk structureHom :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl

/-- The morphism `Spec(K') ⟶ Spec(K)` in `Over S` induced by `algebraMap K K'`,
using compatibility of the two structure morphisms of `Spec(K')`. -/
def specExtendOver {S : Scheme.{u}} {R K R' K' : Type u} [CommRing R] [CommRing K]
    [Algebra R K] [CommRing R'] [CommRing K'] [Algebra R R'] [Algebra K K']
    [Algebra R' K'] (structureHom : Spec (.of R) ⟶ S)
    (specK_compat :
      Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ structureHom =
        Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom) :
    Over.mk
        (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ structureHom) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K K'))) specK_compat

set_option backward.privateInPublic true in
/-- A valuative commutative square over a functor
`F : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)` is a solid diagram with vertical arrow
`Spec(K) ⟶ Spec(R)` over `B`, where `R` is a valuation ring, `K` is a field of
fractions of `R`, and the top of the square is an `F`-point over `Spec(K)`. -/
private structure ValuativeCommSqObj {S : Scheme.{u}} {B : AlgebraicSpace S}
    (F : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)) where
  /-- The valuation ring of a valuative commutative square. -/
  R : Type u
  [commRing : CommRing R]
  [domain : IsDomain R]
  [valuationRing : ValuationRing R]
  /-- The field of fractions of a valuative commutative square. -/
  K : Type u
  [field : Field K]
  [algebra : Algebra R K]
  [isFractionRing : IsFractionRing R K]
  /-- The structure morphism of `Spec(R)` over `S`. -/
  structureHom : Spec (.of R) ⟶ S
  /-- The bottom map `Spec(R) ⟶ B` of algebraic spaces over `S`. -/
  i₂ : ofOver (Over.mk structureHom) ⟶ B
  /-- The generic `F`-point over `Spec(K)`. -/
  point : F.obj (op (CostructuredArrow.mk
    ((ofOverFunctor S).map (specAlgebraMapOver R K structureHom) ≫ i₂)))

set_option backward.privateInPublic true in
/-- Construct a valuative square from a valuation ring, its fraction field,
the spectrum morphisms over the base, and a generic presheaf point. -/
private def ValuativeCommSqObj.of {S : Scheme.{u}} {B : AlgebraicSpace S}
    {F : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)}
    (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (structureHom : Spec (.of R) ⟶ S)
    (i₂ : ofOver (Over.mk structureHom) ⟶ B)
    (point : F.obj (op (CostructuredArrow.mk
      ((ofOverFunctor S).map (specAlgebraMapOver R K structureHom) ≫ i₂)))) :
    ValuativeCommSqObj F where
  R := R
  commRing := inferInstance
  domain := inferInstance
  valuationRing := inferInstance
  K := K
  field := inferInstance
  algebra := inferInstance
  isFractionRing := inferInstance
  structureHom := structureHom
  i₂ := i₂
  point := point

set_option backward.privateInPublic true in
/-- A valuation ring, its fraction field, a morphism from its spectrum to `B`,
and a generic point of the presheaf `F`. -/
abbrev ValuativeCommSq {S : Scheme.{u}} {B : AlgebraicSpace S}
    (F : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)) := ValuativeCommSqObj F

namespace ValuativeCommSq

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
variable {F : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)}

set_option backward.privateInPublic true in
/-- The valuation-ring carrier of a valuative square. -/
abbrev R (sq : ValuativeCommSq F) :
    Type u := ValuativeCommSqObj.R sq

set_option backward.privateInPublic true in
/-- The commutative ring structure of the valuation ring. -/
abbrev commRing (sq : ValuativeCommSq F) :
    CommRing sq.R := ValuativeCommSqObj.commRing sq

attribute [instance] commRing

set_option backward.privateInPublic true in
/-- The domain structure of the valuation ring. -/
abbrev domain (sq : ValuativeCommSq F) :
    IsDomain sq.R := ValuativeCommSqObj.domain sq

attribute [instance] domain

set_option backward.privateInPublic true in
/-- The valuation-ring structure of the test ring. -/
abbrev valuationRing (sq : ValuativeCommSq F) :
    ValuationRing sq.R := ValuativeCommSqObj.valuationRing sq

attribute [instance] valuationRing

set_option backward.privateInPublic true in
/-- The fraction-field carrier of a valuative square. -/
abbrev K (sq : ValuativeCommSq F) :
    Type u := ValuativeCommSqObj.K sq

set_option backward.privateInPublic true in
/-- The field structure of the fraction field. -/
abbrev field (sq : ValuativeCommSq F) :
    Field sq.K := ValuativeCommSqObj.field sq

attribute [instance] field

set_option backward.privateInPublic true in
/-- The algebra structure of the fraction field over the test ring. -/
abbrev algebra (sq : ValuativeCommSq F) :
    Algebra sq.R sq.K := ValuativeCommSqObj.algebra sq

attribute [instance] algebra

set_option backward.privateInPublic true in
/-- The fraction-field property of the generic field. -/
abbrev isFractionRing (sq : ValuativeCommSq F) :
    IsFractionRing sq.R sq.K := ValuativeCommSqObj.isFractionRing sq

attribute [instance] isFractionRing

set_option backward.privateInPublic true in
/-- The structure morphism of the valuation-ring spectrum over `S`. -/
abbrev structureHom (sq : ValuativeCommSq F) :
    Spec (.of sq.R) ⟶ S := ValuativeCommSqObj.structureHom sq

set_option backward.privateInPublic true in
/-- The morphism from the valuation-ring spectrum to `B`. -/
abbrev i₂ (sq : ValuativeCommSq F) :
    ofOver (Over.mk sq.structureHom) ⟶ B := ValuativeCommSqObj.i₂ sq

set_option backward.privateInPublic true in
/-- The generic point of the presheaf in a valuative square. -/
abbrev point (sq : ValuativeCommSq F) :
    F.obj (op (CostructuredArrow.mk
      ((ofOverFunctor S).map (specAlgebraMapOver sq.R sq.K sq.structureHom) ≫ sq.i₂))) := ValuativeCommSqObj.point sq

set_option backward.privateInPublic true in
/-- Construct a valuative commutative square from a valuation ring, a field of
fractions, a structure morphism over `S`, a morphism `Spec(R) ⟶ B`, and an
`F`-point over `Spec(K)`. -/
def of (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (structureHom : Spec (.of R) ⟶ S)
    (i₂ : ofOver (Over.mk structureHom) ⟶ B)
    (point : F.obj (op (CostructuredArrow.mk
      ((ofOverFunctor S).map (specAlgebraMapOver R K structureHom) ≫ i₂)))) :
    ValuativeCommSq F :=
  ValuativeCommSqObj.of R K structureHom i₂ point

/-- `Spec(R)` as a scheme over `S`. -/
abbrev specR (sq : ValuativeCommSq F) : Over S := Over.mk sq.structureHom

/-- `Spec(K)` as a scheme over `S`, via the algebra map `R → K`. -/
abbrev specK (sq : ValuativeCommSq F) : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom)

/-- The vertical morphism `Spec(K) ⟶ Spec(R)` of schemes over `S`. -/
abbrev verticalOver (sq : ValuativeCommSq F) : sq.specK ⟶ sq.specR :=
  specAlgebraMapOver sq.R sq.K sq.structureHom

/-- `Spec(R)` as a scheme over `B`. -/
abbrev schemesOverR (sq : ValuativeCommSq F) : SchemeOver B :=
  CostructuredArrow.mk
    (sq.i₂ : (ofOverFunctor S).obj (Over.mk sq.structureHom) ⟶ B)

/-- `Spec(K)` as a scheme over `B`, via the vertical algebra map. -/
abbrev schemesOverK (sq : ValuativeCommSq F) : SchemeOver B :=
  CostructuredArrow.mk ((ofOverFunctor S).map sq.verticalOver ≫ sq.i₂)

/-- The vertical morphism `Spec(K) ⟶ Spec(R)` of schemes over `B`. -/
abbrev verticalMap (sq : ValuativeCommSq F) : sq.schemesOverK ⟶ sq.schemesOverR :=
  CostructuredArrow.homMk sq.verticalOver rfl

/-- `Spec(R')` as a scheme over `B`, via the algebra map `R → R'`. -/
abbrev schemesOverR'Of (sq : ValuativeCommSq F) (R' : Type u) [CommRing R']
    [Algebra sq.R R'] : SchemeOver B :=
  CostructuredArrow.mk
    ((ofOverFunctor S).map (specAlgebraMapOver sq.R R' sq.structureHom) ≫ sq.i₂)

/-- `Spec(K')` as a scheme over `B`, via the algebra maps `R → R' → K'`. -/
abbrev schemesOverK'Of (sq : ValuativeCommSq F) (R' : Type u) [CommRing R']
    [Algebra sq.R R'] (K' : Type u) [CommRing K'] [Algebra R' K'] : SchemeOver B :=
  CostructuredArrow.mk
    ((ofOverFunctor S).map
        (specAlgebraMapOver R' K'
          (Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom)) ≫
      (ofOverFunctor S).map (specAlgebraMapOver sq.R R' sq.structureHom) ≫ sq.i₂)

/-- The vertical morphism `Spec(K') ⟶ Spec(R')` of schemes over `B`. -/
abbrev verticalMapOf (sq : ValuativeCommSq F) (R' : Type u) [CommRing R']
    [Algebra sq.R R'] (K' : Type u) [CommRing K'] [Algebra R' K'] :
    schemesOverK'Of sq R' K' ⟶ schemesOverR'Of sq R' :=
  CostructuredArrow.mkPrecomp
    ((ofOverFunctor S).map (specAlgebraMapOver sq.R R' sq.structureHom) ≫ sq.i₂)
    (specAlgebraMapOver R' K'
      (Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom))

namespace Extension

attribute [instance] commRing

attribute [instance] domain

attribute [instance] valuationRing

attribute [instance] field

attribute [instance] algebra

attribute [instance] isFractionRing

end Extension

end ValuativeCommSq

namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence

end AlgebraicGeometry.AlgebraicSpace.SchemeOver
