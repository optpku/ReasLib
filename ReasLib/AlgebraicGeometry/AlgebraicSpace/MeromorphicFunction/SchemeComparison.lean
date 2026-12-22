/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.Topology.Sheaves.Pullback.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents
public import ReasLib.Algebra.Category.Ring.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk

/-!
# Associated étale meromorphic-function algebras

If `T` is a scheme over `S`, the Zariski sheaf of meromorphic functions on `T.left` determines an
étale sheaf of rings on `ofOver T` by, on each étale object `U`, taking global sections of the
Zariski sheafification of the pushout presheaf
`W ↦ 𝒪_U(W) ⊗_{(f⁻¹𝒪)(W)} (f⁻¹𝒦_{T.left})(W)` along `f = associatedSchemeHom T U`, then applying
the universe lift `CommRingCat.{u} ⥤ CommRingCat.{u+1}`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The scheme morphism from an étale object `U` over `ofOver T` to the representing scheme
`T.left`. -/
def associatedSchemeHom {S : Scheme.{u}} (T : Over S) (U : smallEtaleSite (ofOver T)) :
    U.left.left ⟶ T.left :=
  (Yoneda.fullyFaithful.preimage (U.hom : yoneda.obj U.left ⟶ yoneda.obj T)).left

/-- `associatedSchemeHom T U` is the underlying scheme morphism of the Yoneda preimage of
`U.hom`. -/
theorem associatedSchemeHom_eq {S : Scheme.{u}} (T : Over S) (U : smallEtaleSite (ofOver T)) :
    associatedSchemeHom T U =
      (Yoneda.fullyFaithful.preimage (U.hom : yoneda.obj U.left ⟶ yoneda.obj T)).left :=
  rfl

/-- Inverse image of a Zariski sheaf of commutative rings on `T.left` along
`associatedSchemeHom T U`. -/
def associatedInverseImage {S : Scheme.{u}} (T : Over S) (U : smallEtaleSite (ofOver T))
    (F : TopCat.Sheaf CommRingCat.{u} T.left.toTopCat) :
    TopCat.Sheaf CommRingCat.{u} U.left.left.toTopCat :=
  (TopCat.Sheaf.pullback CommRingCat.{u} (associatedSchemeHom T U).base).obj F

/-- `associatedInverseImage T U F` is topological sheaf pullback of `F` along
`associatedSchemeHom T U`. -/
theorem associatedInverseImage_eq {S : Scheme.{u}} (T : Over S) (U : smallEtaleSite (ofOver T))
    (F : TopCat.Sheaf CommRingCat.{u} T.left.toTopCat) :
    associatedInverseImage T U F =
      (TopCat.Sheaf.pullback CommRingCat.{u} (associatedSchemeHom T U).base).obj F :=
  rfl

/-- The underlying continuous maps of a triangle `U ⟶ V ⟶ T.left` agree. -/
theorem associatedSchemeHom_base_comp {S : Scheme.{u}} (T : Over S)
    {U V : smallEtaleSite (ofOver T)} (φ : U ⟶ V) :
    φ.left.left.base ≫ (associatedSchemeHom T V).base = (associatedSchemeHom T U).base :=
  congrArg (fun f : U.left.left ⟶ T.left ↦ f.base)
    (congrArg Over.Hom.left
      ((Yoneda.fullyFaithful.preimage_comp ((ofOverFunctor S).map φ.left) V.hom).symm.trans
        (congrArg Yoneda.fullyFaithful.preimage φ.w)))

/-- Restriction of inverse-image sections along a morphism in the small étale site, evaluated on a
Zariski open of the target. -/
def associatedInverseImageMap {S : Scheme.{u}} (T : Over S)
    {U V : smallEtaleSite (ofOver T)} (φ : U ⟶ V)
    (F : TopCat.Sheaf CommRingCat.{u} T.left.toTopCat)
    (W : Opens V.left.left.toTopCat) :
    (associatedInverseImage T V F).obj.obj (op W) ⟶
      (associatedInverseImage T U F).obj.obj (op ((Opens.map φ.left.left.base).obj W)) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} φ.left.left.base).unit.app
      (associatedInverseImage T V F)).hom.app (op W) ≫
    ((TopCat.Sheaf.pullbackComp (A := CommRingCat.{u})
        φ.left.left.base (associatedSchemeHom T V).base).hom.app F).hom.app
      (op ((Opens.map φ.left.left.base).obj W)) ≫
    ((TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
        (associatedSchemeHom_base_comp T φ)).hom.app F).hom.app
      (op ((Opens.map φ.left.left.base).obj W))

/-- `associatedInverseImageMap` is unit, composition, and congruence of inverse images. -/
theorem associatedInverseImageMap_eq {S : Scheme.{u}} (T : Over S)
    {U V : smallEtaleSite (ofOver T)} (φ : U ⟶ V)
    (F : TopCat.Sheaf CommRingCat.{u} T.left.toTopCat)
    (W : Opens V.left.left.toTopCat) :
    associatedInverseImageMap T φ F W =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} φ.left.left.base).unit.app
          (associatedInverseImage T V F)).hom.app (op W) ≫
        ((TopCat.Sheaf.pullbackComp (A := CommRingCat.{u})
            φ.left.left.base (associatedSchemeHom T V).base).hom.app F).hom.app
          (op ((Opens.map φ.left.left.base).obj W)) ≫
        ((TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
            (associatedSchemeHom_base_comp T φ)).hom.app F).hom.app
          (op ((Opens.map φ.left.left.base).obj W)) :=
  rfl

/-- The adjoint structure-sheaf map `f⁻¹ 𝒪_{T.left} ⟶ 𝒪_U` on a Zariski open. -/
def associatedInverseImageStructureHom {S : Scheme.{u}} (T : Over S)
    (U : smallEtaleSite (ofOver T)) (W : Opens U.left.left.toTopCat) :
    (associatedInverseImage T U T.left.sheaf).obj.obj (op W) ⟶
      U.left.left.sheaf.obj.obj (op W) :=
  (RingedSpace.Hom.inverseImageStructureSheafHomComm
      (associatedSchemeHom T U).toLRSHom.toShHom).hom.app (op W)

/-- `associatedInverseImageStructureHom` is the component of the inverse-image adjunction
transpose of `associatedSchemeHom T U`. -/
theorem associatedInverseImageStructureHom_eq {S : Scheme.{u}} (T : Over S)
    (U : smallEtaleSite (ofOver T)) (W : Opens U.left.left.toTopCat) :
    associatedInverseImageStructureHom T U W =
      (RingedSpace.Hom.inverseImageStructureSheafHomComm
          (associatedSchemeHom T U).toLRSHom.toShHom).hom.app (op W) :=
  rfl

/-- The inverse image of `𝒪_{T.left} ⟶ 𝒦_{T.left}` on a Zariski open. -/
def associatedInverseImageMeromorphicHom {S : Scheme.{u}} (T : Over S)
    (U : smallEtaleSite (ofOver T)) (W : Opens U.left.left.toTopCat) :
    (associatedInverseImage T U T.left.sheaf).obj.obj (op W) ⟶
      (associatedInverseImage T U
        T.left.toLocallyRingedSpace.meromorphicFunctionSheaf).obj.obj (op W) :=
  ((TopCat.Sheaf.pullback CommRingCat.{u} (associatedSchemeHom T U).base).map
      T.left.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op W)

/-- `associatedInverseImageMeromorphicHom` is the component of the inverse image of
`toMeromorphicFunctionSheafHom` on `T.left`. -/
theorem associatedInverseImageMeromorphicHom_eq {S : Scheme.{u}} (T : Over S)
    (U : smallEtaleSite (ofOver T)) (W : Opens U.left.left.toTopCat) :
    associatedInverseImageMeromorphicHom T U W =
      ((TopCat.Sheaf.pullback CommRingCat.{u} (associatedSchemeHom T U).base).map
          T.left.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op W) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
