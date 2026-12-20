/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.MapsIntoAffineOpen
public import ReasLib.RingTheory.RingHom.SquareZero.Map
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.Deformation.SquareZero
public import ReasLib.RingTheory.RingHom.SquareZero.Solution

/-!
# Objects over spectra and square-zero deformation situations

Objects over affine spectra, their square-zero deformation situations, lifts,
and the induced maps on kernel modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

namespace Spectrum

/-- An object of `X` over `Spec(A) → S` for an `S`-algebra whose spectrum maps
into an affine open of `S`. -/
structure ObjectOverSpec (X : GroupoidsOver S) extends CommRingCat.{u} where
  /-- Structure morphism `Spec(A) ⟶ S`. -/
  toS : Spec toCommRingCat ⟶ S
  /-- `Spec(A) ⟶ S` factors through an affine open of `S`. -/
  mapsIntoAffineOpen : toS.MapsIntoAffineOpen
  /-- The object `x` of the total category of `X`. -/
  obj : X.total
  /-- `x` lies over `Spec(A) ⟶ S`. -/
  over_obj : X.p.obj obj = Over.mk toS

/-- The fiber object over the structure morphism of an object over a spectrum. -/
def ObjectOverSpec.toFiber {X : GroupoidsOver S} (ξ : ObjectOverSpec X) :
    X.p.Fiber (Over.mk ξ.toS) :=
  Functor.Fiber.mk ξ.over_obj

end Spectrum

/-- An object over an affine spectrum whose structure morphism maps into an affine open. -/
abbrev ObjectOverSpec (X : GroupoidsOver S) := Spectrum.ObjectOverSpec X

namespace ObjectOverSpec

variable {X : GroupoidsOver S}

/-- The underlying type of the coefficient ring of an object over a spectrum. -/
abbrev carrier (ξ : ObjectOverSpec X) : Type u := ξ.toCommRingCat.carrier

/-- The canonical commutative ring structure on the coefficient ring. -/
abbrev commRing (ξ : ObjectOverSpec X) : CommRing ξ.carrier := ξ.toCommRingCat.commRing

/-- The coefficient ring as a bundled commutative ring. -/
abbrev ring (ξ : ObjectOverSpec X) : CommRingCat.{u} := ξ.toCommRingCat

/-- The underlying total-category object of an object over a spectrum. -/
abbrev obj (ξ : ObjectOverSpec X) : X.total := Spectrum.ObjectOverSpec.obj ξ

/-- Package a ring, a structure morphism into an affine open, and an object over
its spectrum. -/
def of (carrier : Type u) [CommRing carrier]
    (toS : Spec (CommRingCat.of carrier) ⟶ S) (mapsIntoAffineOpen : toS.MapsIntoAffineOpen)
    (obj : X.total) (over_obj : X.p.obj obj = Over.mk toS) :
    ObjectOverSpec X where
  toCommRingCat := CommRingCat.of carrier
  toS := toS
  mapsIntoAffineOpen := mapsIntoAffineOpen
  obj := obj
  over_obj := over_obj

/-- The morphism `Spec(B) ⟶ Spec(A)` over `S` induced by a ring map compatible
with the structure morphisms. -/
def specOverMap {ξ η : ObjectOverSpec X} (toRingHom : ξ.carrier →+* η.carrier)
    (toS_comp : Spec.map (CommRingCat.ofHom toRingHom) ≫ ξ.toS = η.toS) :
    Over.mk η.toS ⟶ Over.mk ξ.toS :=
  Over.homMk (Spec.map (CommRingCat.ofHom toRingHom)) toS_comp

/-- A morphism of objects over spectra along `A → B`, with restriction arrow
`y ⟶ x` over `Spec(B) ⟶ Spec(A)`. -/
structure Hom (ξ η : ObjectOverSpec X) where
  /-- Underlying ring homomorphism `A → B`. -/
  toRingHom : ξ.carrier →+* η.carrier
  /-- `Spec(B) ⟶ Spec(A) ⟶ S` recovers the structure map of the target. -/
  toS_comp : Spec.map (CommRingCat.ofHom toRingHom) ≫ ξ.toS = η.toS
  /-- Restriction arrow `y ⟶ x` in the total category. -/
  restriction : η.obj ⟶ ξ.obj
  /-- The restriction arrow lies over `Spec.map` of the ring homomorphism. -/
  isHomLift : X.p.IsHomLift (specOverMap toRingHom toS_comp) restriction

/-- Package a ring map, a triangle over `S`, and a restriction arrow as a
morphism of objects over spectra. -/
def Hom.of {ξ η : ObjectOverSpec X} (toRingHom : ξ.carrier →+* η.carrier)
    (toS_comp : Spec.map (CommRingCat.ofHom toRingHom) ≫ ξ.toS = η.toS)
    (restriction : η.obj ⟶ ξ.obj)
    (isHomLift : X.p.IsHomLift (ObjectOverSpec.specOverMap toRingHom toS_comp) restriction) :
    Hom ξ η where
  toRingHom := toRingHom
  toS_comp := toS_comp
  restriction := restriction
  isHomLift := isHomLift

/-- The morphism `Spec(B) ⟶ Spec(A)` over `S` induced by a morphism of objects
over spectra. -/
def Hom.overMap {ξ η : ObjectOverSpec X} (f : Hom ξ η) :
    Over.mk η.toS ⟶ Over.mk ξ.toS :=
  specOverMap f.toRingHom f.toS_comp

end ObjectOverSpec

/-- A deformation situation `(x, A' → A)`: a square-zero surjection of
`S`-algebras together with an object of `X` over `Spec(A)`. -/
structure DeformationSituation (X : GroupoidsOver S) extends ObjectOverSpec X where
  /-- Source ring `A'` of the square-zero extension. -/
  sourceRing : CommRingCat.{u}
  /-- Square-zero surjection `A' → A`. -/
  extension : RingHom.SquareZeroExtension.Map sourceRing toCommRingCat
  /-- Structure morphism `Spec(A') ⟶ S`. -/
  sourceToS : Spec sourceRing ⟶ S
  /-- `Spec(A) ⟶ Spec(A') ⟶ S` recovers the structure map of `A`. -/
  toS_comp : Spec.map (CommRingCat.ofHom extension.hom) ≫ sourceToS = toS

namespace DeformationSituation

variable {X : GroupoidsOver S}

/-- The underlying type of the source ring of a deformation situation. -/
abbrev source (σ : DeformationSituation X) : Type u := σ.sourceRing

/-- The ring homomorphism defining the square-zero extension. -/
abbrev toCarrier (σ : DeformationSituation X) : σ.source →+* σ.carrier :=
  σ.extension.hom

/-- The extension map of a deformation situation is a square-zero extension. -/
theorem isSquareZero (σ : DeformationSituation X) : σ.toCarrier.IsSquareZeroExtension :=
  σ.extension.property

/-- Package a square-zero extension of `S`-algebras and an object over
`Spec(A)` as a deformation situation. -/
def of (carrier source : Type u) [CommRing carrier] [CommRing source]
    (toS : Spec (CommRingCat.of carrier) ⟶ S) (mapsIntoAffineOpen : toS.MapsIntoAffineOpen)
    (obj : X.total) (over_obj : X.p.obj obj = Over.mk toS)
    (toCarrier : source →+* carrier) [toCarrier.IsSquareZeroExtension]
    (sourceToS : Spec (CommRingCat.of source) ⟶ S)
    (toS_comp : Spec.map (CommRingCat.ofHom toCarrier) ≫ sourceToS = toS) :
    DeformationSituation X where
  toCommRingCat := CommRingCat.of carrier
  toS := toS
  mapsIntoAffineOpen := mapsIntoAffineOpen
  obj := obj
  over_obj := over_obj
  sourceRing := CommRingCat.of source
  extension := RingHom.SquareZeroExtension.Map.of toCarrier
  sourceToS := sourceToS
  toS_comp := toS_comp

/-- The thickening `Spec(A) ⟶ Spec(A')` over `S`. -/
def thickening (σ : DeformationSituation X) :
    Over.mk σ.toS ⟶ Over.mk σ.sourceToS :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toCarrier)) σ.toS_comp

/-- A lift of `x` along the thickening `Spec(A) ⟶ Spec(A')`. -/
structure ObjectLift (σ : DeformationSituation X) where
  /-- The lifted object `x'` over `Spec(A')`. -/
  obj' : X.total
  /-- The arrow `x ⟶ x'` in the total category. -/
  hom : σ.obj ⟶ obj'
  /-- The arrow lies over `Spec.map (A' → A)`. -/
  isHomLift : X.p.IsHomLift (thickening σ) hom

/-- Package a total-category arrow over `Spec(A) ⟶ Spec(A')` as a lift of a
deformation situation. -/
def ObjectLift.of (σ : DeformationSituation X) (obj' : X.total) (hom : σ.obj ⟶ obj')
    (isHomLift : X.p.IsHomLift
      (thickening σ) hom) :
    ObjectLift σ where
  obj' := obj'
  hom := hom
  isHomLift := isHomLift

/-- A morphism of deformation situations, covariant in `A → B`: ring maps
`A → B` and `A' → B'` making the square commute, together with a restriction
arrow `y ⟶ x` over `Spec(B) ⟶ Spec(A)`. -/
structure Hom (σ τ : DeformationSituation X)
    extends ObjectOverSpec.Hom σ.toObjectOverSpec τ.toObjectOverSpec where
  /-- Ring homomorphism `A' → B'` of the square-zero sources. -/
  toSourceHom : σ.source →+* τ.source
  /-- `Spec(B') ⟶ Spec(A') ⟶ S` recovers the structure map of `B'`. -/
  sourceToS_comp : Spec.map (CommRingCat.ofHom toSourceHom) ≫ σ.sourceToS = τ.sourceToS
  /-- The square `A' → B'`, `A' → A`, `B' → B`, `A → B` commutes. -/
  commSq : τ.toCarrier.comp toSourceHom = toRingHom.comp σ.toCarrier

/-- Package ring maps of sources and targets, the commuting square, and a
restriction arrow as a morphism of deformation situations. -/
def Hom.of {σ τ : DeformationSituation X} (toRingHom : σ.carrier →+* τ.carrier)
    (toS_comp : Spec.map (CommRingCat.ofHom toRingHom) ≫ σ.toS = τ.toS)
    (restriction : τ.obj ⟶ σ.obj)
    (isHomLift : X.p.IsHomLift (ObjectOverSpec.specOverMap toRingHom toS_comp) restriction)
    (toSourceHom : σ.source →+* τ.source)
    (sourceToS_comp : Spec.map (CommRingCat.ofHom toSourceHom) ≫ σ.sourceToS = τ.sourceToS)
    (commSq : τ.toCarrier.comp toSourceHom = toRingHom.comp σ.toCarrier) :
    Hom σ τ where
  toRingHom := toRingHom
  toS_comp := toS_comp
  restriction := restriction
  isHomLift := isHomLift
  toSourceHom := toSourceHom
  sourceToS_comp := sourceToS_comp
  commSq := commSq

end DeformationSituation

end AlgebraicGeometry.GroupoidsOver
