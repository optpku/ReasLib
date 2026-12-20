/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.ToSpec

/-!
# Spec-fibre products of algebraic spaces

An algebraic space `X` over `S` may be base-changed along a ring map
`Γ(X, 𝒪_X) ⟶ A'` by forming the fibre product of `toSpecGamma` with the
sliced morphism `Spec A' ⟶ Spec Γ(X, 𝒪_X)` over `S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The scheme over `S` obtained by pulling `Spec R` back along the unique morphism
`S ⟶ Spec ℤ`. -/
def specOver (S : Scheme.{u}) (R : CommRingCat.{u}) : Over S :=
  (Over.pullback (specULiftZIsTerminal.from S)).obj (overSpecZ (Spec R))

/-- `specOver S R` is the pullback of `overSpecZ (Spec R)` along `S ⟶ Spec ℤ`. -/
theorem specOver_eq (S : Scheme.{u}) (R : CommRingCat.{u}) :
    specOver S R =
      (Over.pullback (specULiftZIsTerminal.from S)).obj (overSpecZ (Spec R)) :=
  rfl

/-- The algebraic space over `S` represented by `S ×_{Spec ℤ} Spec R`. -/
def slicedSpecSpace (S : Scheme.{u}) (R : CommRingCat.{u}) : AlgebraicSpace S :=
  ofOver (specOver S R)

/-- `slicedSpecSpace S R` is the representable algebraic space attached to `specOver S R`. -/
theorem slicedSpecSpace_eq (S : Scheme.{u}) (R : CommRingCat.{u}) :
    slicedSpecSpace S R = ofOver (specOver S R) :=
  rfl

/-- The sliced spectrum of `Γ(X, 𝒪_X)` recovers `specGamma X`. -/
theorem specSpace_globalSectionsRing {S : Scheme.{u}} (X : AlgebraicSpace S) :
    slicedSpecSpace S (globalSectionsRing X) = specGamma X :=
  rfl

/-- `Spec.map φ` is a morphism over `Spec ℤ`. -/
theorem specMap_w {R R' : CommRingCat.{u}} (φ : R ⟶ R') :
    Spec.map φ ≫ specULiftZIsTerminal.from (Spec R) =
      specULiftZIsTerminal.from (Spec R') :=
  specULiftZIsTerminal.hom_ext _ _

/-- The morphism `Spec R' ⟶ Spec R` over `S`, as the base change of `Spec.map φ`
along `S ⟶ Spec ℤ`. -/
def specMapOver (S : Scheme.{u}) {R R' : CommRingCat.{u}} (φ : R ⟶ R') :
    specOver S R' ⟶ specOver S R :=
  (Over.pullback (specULiftZIsTerminal.from S)).map (Over.homMk (Spec.map φ) (specMap_w φ))

/-- `specMapOver S φ` is `Over.pullback.map` of `Over.homMk` of `Spec.map φ`. -/
theorem specMapOver_eq (S : Scheme.{u}) {R R' : CommRingCat.{u}} (φ : R ⟶ R') :
    specMapOver S φ =
      (Over.pullback (specULiftZIsTerminal.from S)).map
        (Over.homMk (Spec.map φ) (specMap_w φ)) :=
  rfl

/-- The morphism of algebraic spaces over `S` induced by a ring map `R ⟶ R'`. -/
def specMap (S : Scheme.{u}) {R R' : CommRingCat.{u}} (φ : R ⟶ R') :
    slicedSpecSpace S R' ⟶ slicedSpecSpace S R :=
  ofOverMap (specMapOver S φ)

/-- `specMap S φ` is `ofOverMap` of `specMapOver S φ`. -/
theorem specMap_eq (S : Scheme.{u}) {R R' : CommRingCat.{u}} (φ : R ⟶ R') :
    specMap S φ = ofOverMap (specMapOver S φ) :=
  rfl

/-- The scheme projection from the sliced spectrum over `S` to `Spec R`. -/
def specSpace_fst (S : Scheme.{u}) (R : CommRingCat.{u}) :
    (specOver S R).left ⟶ Spec R :=
  pullback.fst (overSpecZ (Spec R)).hom (specULiftZIsTerminal.from S)

namespace GlobalSections

/-- The scheme map to `Spec R` obtained by restricting a morphism into the sliced
spectrum to the chosen atlas and projecting to `Spec R`. -/
def specSpaceAtlasMap {S : Scheme.{u}} {Y : AlgebraicSpace S} {R : CommRingCat.{u}}
    (f : Y ⟶ slicedSpecSpace S R) : (chosenPresentation Y).U.left ⟶ Spec R :=
  (Yoneda.fullyFaithful.preimage
    ((chosenPresentation Y).atlas ≫ f :
      yoneda.obj (chosenPresentation Y).U ⟶ yoneda.obj (specOver S R))).left ≫
    specSpace_fst S R

end GlobalSections

end AlgebraicGeometry.AlgebraicSpace
