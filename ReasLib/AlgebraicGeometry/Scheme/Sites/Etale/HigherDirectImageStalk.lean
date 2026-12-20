/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types

/-!
# Strictly henselized fibers and étale cohomology

At a geometric point of the base, the strictly henselized fiber is obtained by
pulling back the scheme morphism along the spectrum of a chosen strict
henselization of the local ring. This module defines the projection back to the
source, inverse image along that projection for abelian étale sheaves and
derived objects, and derived étale global sections on the fiber. These are the
constructions on the fiber used in the study of higher direct image stalks.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (s : GeometricPoint S)
variable (Rsh : Type u) [CommRing Rsh]
variable [Algebra (S.presheaf.stalk s.image) Rsh]
variable [IsStrictHenselizationOf (S.presheaf.stalk s.image) Rsh]

/-- The henselized fibre `X ×_S Spec(Rsh)` of `f` at a geometric point, for a chosen
strict henselization `Rsh` of the Zariski stalk `𝒪_{S,s}`. When `Rsh` is
`etaleLocalRing`, this recovers `X ×_S Spec(𝒪_{S,s̄}^{sh})`. -/
abbrev henselizedFiber : Scheme.{u} :=
  pullback f (strictHenselizationMap S s Rsh)

/-- The henselized fibre is the chosen fibre product of `f` with the
strict-henselization map. -/
theorem henselizedFiber_def :
    henselizedFiber f s Rsh = pullback f (strictHenselizationMap S s Rsh) :=
  rfl

/-- The projection `p : X ×_S Spec(Rsh) ⟶ X` of the henselized fibre. -/
def henselizedFiberToX : henselizedFiber f s Rsh ⟶ X :=
  pullback.fst f (strictHenselizationMap S s Rsh)

/-- The projection is the first projection of the chosen fibre product. -/
theorem henselizedFiberToX_def :
    henselizedFiberToX f s Rsh = pullback.fst f (strictHenselizationMap S s Rsh) :=
  rfl

variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasExt (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [Abelian (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u})]
variable [EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology
    AddCommGrpCat.{u})]
variable [HasDerivedCategory AddCommGrpCat.{u}]
variable [(etaleAbelianPushforward f).Additive]
variable [((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPushforwardContinuous
    AddCommGrpCat.{u} X.smallEtaleTopology
    (henselizedFiber f s Rsh).smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback AddCommGrpCat.{u}
    X.smallEtaleTopology (henselizedFiber f s Rsh).smallEtaleTopology).Additive]
variable [PreservesFiniteLimits
    ((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology (henselizedFiber f s Rsh).smallEtaleTopology)]
variable [PreservesFiniteColimits
    ((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology (henselizedFiber f s Rsh).smallEtaleTopology)]
variable [(sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
    s.toSmallEtalePoint.presheafFiber).Additive]
variable [PreservesFiniteLimits
    (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
      s.toSmallEtalePoint.presheafFiber)]
variable [PreservesFiniteColimits
    (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
      s.toSmallEtalePoint.presheafFiber)]
variable [IsGrothendieckAbelian
    (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u})]
variable [(siteAbelianSectionsFunctor (henselizedFiber f s Rsh).smallEtaleTopology
    (globalEtale (henselizedFiber f s Rsh))).Additive]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (siteAbelianSectionsFunctor (henselizedFiber f s Rsh).smallEtaleTopology
        (globalEtale (henselizedFiber f s Rsh))))
    (HomologicalComplex.quasiIso
      (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u})
      (ComplexShape.up ℤ))]

/-- Inverse image of an abelian étale sheaf along the henselized-fibre projection. -/
def henselizedSheafPullback
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u} :=
  ((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback
    AddCommGrpCat.{u} X.smallEtaleTopology
    (henselizedFiber f s Rsh).smallEtaleTopology).obj F

/-- Derived inverse image of an object of `D(X_étale)` along the henselized-fibre projection. -/
noncomputable def henselizedDerivedPullback
    (K : DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})) :
    DerivedCategory
      (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u}) :=
  ((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback
    AddCommGrpCat.{u} X.smallEtaleTopology
    (henselizedFiber f s Rsh).smallEtaleTopology).mapDerivedCategory.obj K

/-- Derived étale global sections on the henselized fibre. -/
noncomputable def henselizedDerivedGlobalSections :
    DerivedCategory
      (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u}) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  RightDerived.Cochain.functor
    (siteAbelianSectionsFunctor (henselizedFiber f s Rsh).smallEtaleTopology
      (globalEtale (henselizedFiber f s Rsh)))

end AlgebraicGeometry.Scheme.Etale

end
