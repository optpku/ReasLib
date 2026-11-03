/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Data.ZMod.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Boolean

/-!
# Finite-part restriction of étale compactly supported 𝐅₂

For a separated locally quasi-finite morphism of schemes, compactly supported
sections of the constant 𝐅₂ sheaf on the small étale site compare with the
restriction of `(X/Y)_fin` along `Scheme.Etale.forget`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePart

/-- The coefficient object of the constant 𝐅₂ sheaf, as `ULift (ZMod 2)`. -/
abbrev f2Coeff : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} (ZMod 2))

/-- Unfolding `f2Coeff` recovers `AddCommGrpCat.of (ULift (ZMod 2))`. -/
theorem f2Coeff_eq : f2Coeff = AddCommGrpCat.of (ULift.{u} (ZMod 2)) :=
  rfl

/-- The constant étale sheaf of 𝐅₂ on a scheme. -/
abbrev constantF2 (S : Scheme.{u})
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}] :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  (constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj f2Coeff

/-- Unfolding `constantF2` recovers the constant sheaf on `f2Coeff`. -/
theorem constantF2_obj (S : Scheme.{u})
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}] :
    constantF2 S =
      (constantSheaf S.smallEtaleTopology AddCommGrpCat.{u}).obj f2Coeff :=
  rfl

/-- The sheafification unit of the constant 𝐅₂ presheaf at an étale object. -/
def constantF2ToSheafify {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}] (U : S.Etale) :
    f2Coeff ⟶ (constantF2 S).obj.obj (op U) :=
  (toSheafify S.smallEtaleTopology ((Functor.const S.Etaleᵒᵖ).obj f2Coeff)).app
    (op U)

/-- `constantF2ToSheafify` is the sheafification unit of the constant 𝐅₂
presheaf. -/
theorem constantF2ToSheafify_eq {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}] (U : S.Etale) :
    constantF2ToSheafify U =
      (toSheafify S.smallEtaleTopology
          ((Functor.const S.Etaleᵒᵖ).obj f2Coeff)).app (op U) :=
  rfl

/-- The morphism `Over.mk f ⟶ Over.mk (𝟙 Y)` associated to a scheme morphism
`f : X ⟶ Y`. -/
def ofSchemeHomOver {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Over.mk f ⟶ Over.mk (𝟙 Y) :=
  Over.homMk f (Category.comp_id f)

/-- `ofSchemeHomOver f` is `Over.homMk` of the identity triangle on `Y`. -/
theorem ofSchemeHomOver_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ofSchemeHomOver f = Over.homMk f (Category.comp_id f) :=
  rfl

/-- A scheme morphism `f : X ⟶ Y`, viewed as a morphism of algebraic spaces over
`Y`. -/
def ofSchemeHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ofOver (Over.mk f) ⟶ ofOver (Over.mk (𝟙 Y)) :=
  ofOverMap (ofSchemeHomOver f)

/-- `ofSchemeHom f` is `ofOverMap` of `ofSchemeHomOver f`. -/
theorem ofSchemeHom_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ofSchemeHom f = ofOverMap (ofSchemeHomOver f) :=
  rfl

/-- The underlying scheme morphism of `ofSchemeHomOver f` is `f`. -/
theorem ofSchemeHomOver_left {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (ofSchemeHomOver f).left = f :=
  rfl

/-- An étale `Y`-scheme, as a morphism of algebraic spaces over `Y`. -/
def etaleOverMap {Y : Scheme.{u}} (V : Y.Etale) :
    ofOver ((Scheme.Etale.forget Y).obj V) ⟶ ofOver (Over.mk (𝟙 Y)) :=
  ofOverMap (Over.homMk V.hom (Category.comp_id V.hom))

/-- `etaleOverMap V` is `ofOverMap` of the structure map `V ⟶ Y`. -/
theorem etaleOverMap_eq {Y : Scheme.{u}} (V : Y.Etale) :
    etaleOverMap V = ofOverMap (Over.homMk V.hom (Category.comp_id V.hom)) :=
  rfl

/-- A `T`-point of `ofOver U` determines the corresponding morphism `T ⟶ U` over the
base. -/
def ofOverPoint {Y : Scheme.{u}} {U : Over Y} {T : (Over Y)ᵒᵖ}
    (p : (ofOver U).functorOfPoints.obj T) : T.unop ⟶ U :=
  (yonedaEquiv.symm p).app (op T.unop) (𝟙 _)

/-- `ofOverPoint` evaluates the Yoneda inverse of a `T`-point at the identity of `T`. -/
theorem ofOverPoint_eq {Y : Scheme.{u}} {U : Over Y} {T : (Over Y)ᵒᵖ}
    (p : (ofOver U).functorOfPoints.obj T) :
    ofOverPoint p = (yonedaEquiv.symm p).app (op T.unop) (𝟙 _) :=
  rfl

/-- The identity `T`-point of `ofOver T`. -/
def ofOverIdPoint {Y : Scheme.{u}} (T : Over Y) :
    (ofOver T).functorOfPoints.obj (op T) :=
  yonedaEquiv (𝟙 (yoneda.obj T))

/-- `ofOverIdPoint T` is the Yoneda class of the identity of `yoneda.obj T`. -/
theorem ofOverIdPoint_eq {Y : Scheme.{u}} (T : Over Y) :
    ofOverIdPoint T = yonedaEquiv (𝟙 (yoneda.obj T)) :=
  rfl

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The scheme `V ×_Y X` as a scheme over `Y`. -/
def fiberAsOver (V : Y.Etale) : Over Y :=
  Over.mk (((smallEtalePullback f).obj V).hom ≫ f)

/-- The structure morphism of `fiberAsOver V` is the composite of the étale
pullback structure map with `f`. -/
theorem fiberAsOver_hom (V : Y.Etale) :
    (fiberAsOver f V).hom = ((smallEtalePullback f).obj V).hom ≫ f :=
  rfl

variable [LocallyOfFiniteType f]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]

/-- The clopen level set of the characteristic function of an open `Z ⊆ U`. -/
def supportLevelOpen {U : X.Etale} (Z : U.left.Opens) (hZ : IsClosed Z.carrier)
    (b : ZMod 2) : U.left.Opens :=
  if b = 1 then Z else ⟨Z.carrierᶜ, isOpen_compl_iff.mpr hZ⟩

/-- The étale `X`-scheme cut out by a characteristic level set. -/
def supportLevelEtale {U : X.Etale} (Z : U.left.Opens) (hZ : IsClosed Z.carrier)
    (b : ZMod 2) : X.Etale :=
  Scheme.Etale.mk ((supportLevelOpen Z hZ b).ι ≫ U.hom)

omit [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}] in
/-- The structure morphism of a characteristic level set is the open immersion
followed by `U.hom`. -/
theorem supportLevelEtale_hom {U : X.Etale} (Z : U.left.Opens)
    (hZ : IsClosed Z.carrier) (b : ZMod 2) :
    (supportLevelEtale Z hZ b).hom = (supportLevelOpen Z hZ b).ι ≫ U.hom :=
  rfl

/-- Constant 𝐅₂-sections on characteristic level sets. -/
def supportLevelFamily {U : X.Etale} (Z : U.left.Opens)
    (hZ : IsClosed Z.carrier) (b : ZMod 2) :
    f2Coeff ⟶ (constantF2 X).obj.obj (op (supportLevelEtale Z hZ b)) :=
  (if b = 1 then 𝟙 f2Coeff else 0) ≫
    constantF2ToSheafify (supportLevelEtale Z hZ b)

/-- The level-set family is the sheafification unit, scaled by the 𝐅₂-value. -/
theorem supportLevelFamily_eq {U : X.Etale} (Z : U.left.Opens)
    (hZ : IsClosed Z.carrier) (b : ZMod 2) :
    supportLevelFamily Z hZ b =
      (if b = 1 then 𝟙 f2Coeff else 0) ≫
        constantF2ToSheafify (supportLevelEtale Z hZ b) :=
  rfl

variable [AlgebraicGeometry.IsSeparated f] [LocallyQuasiFinite f]

end AlgebraicGeometry.AlgebraicSpace.FinitePart
