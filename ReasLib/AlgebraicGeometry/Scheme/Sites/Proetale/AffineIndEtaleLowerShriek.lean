/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Functor.FreeAbelian
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Hom
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint
public import ReasLib.CategoryTheory.Sites.WeaklyContractible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.AffineIndEtaleClosedImmersion

/-!
# Lower shriek along an affine closed immersion

Left adjoints of inverse image on affine ind-étale sites are obtained by
sending weakly contractible representables `h_V` to `h_{v(V)}` (and `ℤ_V` to
`ℤ_{v(V)}`) and extending by colimits along that full subcategory of the
sheaf category. This is not presheaf left Kan extension along `v`.
-/

public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open CategoryTheory.ObjectProperty
open CostructuredArrow
open Opposite
open AlgebraicGeometry
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z]

namespace AffineIndEtale

/-- Weakly contractible objects of the affine ind-étale site, as an object
property. -/
@[expose] def weaklyContractible (S : Scheme.{u}) [IsAffine S] :
    ObjectProperty (AffineIndEtale S) :=
  fun U ↦ (affineIndEtaleTopology S).IsWeaklyContractible U

/-- Weakly contractible objects are those for which the affine ind-étale
topology is weakly contractible. -/
theorem weaklyContractible_iff (S : Scheme.{u}) [IsAffine S]
    (U : AffineIndEtale S) :
    weaklyContractible S U ↔
      (affineIndEtaleTopology S).IsWeaklyContractible U :=
  Iff.rfl

/-- Objects of the weakly contractible full subcategory are weakly
contractible. -/
instance weaklyContractible_obj
    (S : Scheme.{u}) [IsAffine S]
    (V : (weaklyContractible S).FullSubcategory) :
    (affineIndEtaleTopology S).IsWeaklyContractible V.obj :=
  V.property

/-- Sheafified Yoneda on weakly contractible affine ind-étale objects. -/
@[expose] def weaklyContractibleSheafifiedRepresentable
    (S : Scheme.{u}) [IsAffine S] :
    (weaklyContractible S).FullSubcategory ⥤
      Sheaf (affineIndEtaleTopology S) (Type (u + 1)) :=
  (weaklyContractible S).ι ⋙
    (affineIndEtaleTopology S).sheafifiedRepresentableFunctor

/-- Sheafified Yoneda on weakly contractible objects is inclusion followed by
sheafified representables. -/
theorem weaklyContractibleSheafifiedRepresentable_def
    (S : Scheme.{u}) [IsAffine S] :
    weaklyContractibleSheafifiedRepresentable S =
      (weaklyContractible S).ι ⋙
        (affineIndEtaleTopology S).sheafifiedRepresentableFunctor :=
  rfl

/-- Free abelian sheaf represented by a weakly contractible affine object. -/
abbrev weaklyContractibleFreeAbelianObj
    (S : Scheme.{u}) [IsAffine S]
    (V : (weaklyContractible S).FullSubcategory) :
    Sheaf (affineIndEtaleTopology S) AddCommGrpCat.{u + 1} :=
  (affineIndEtaleTopology S).freeAbelianSheafFunctor.{u + 1}.obj
    (uliftYoneda.{u + 1}.obj V.obj)

/-- Weakly contractible free abelian generators with ALL abelian sheaf morphisms.
The induced category retains additive relations, not just scheme reindexing maps. -/
abbrev WeaklyContractibleAbelian
    (S : Scheme.{u}) [IsAffine S] :=
  InducedCategory (Sheaf (affineIndEtaleTopology S) AddCommGrpCat.{u + 1})
    (weaklyContractibleFreeAbelianObj S)

/-- The fully faithful inclusion of these free generators into abelian sheaves. -/
@[expose] def weaklyContractibleFreeAbelian
    (S : Scheme.{u}) [IsAffine S] :
    WeaklyContractibleAbelian S ⥤
      Sheaf (affineIndEtaleTopology S) AddCommGrpCat.{u + 1} :=
  inducedFunctor (weaklyContractibleFreeAbelianObj S)

/-- The inclusion uses the canonical induced-category functor. -/
theorem weaklyContractibleFreeAbelian_def
    (S : Scheme.{u}) [IsAffine S] :
    weaklyContractibleFreeAbelian S =
      inducedFunctor (weaklyContractibleFreeAbelianObj S) := rfl

/-- A morphism in the generator category is its specified abelian sheaf map. -/
theorem weaklyContractibleFreeAbelian_map
    (S : Scheme.{u}) [IsAffine S]
    {V W : WeaklyContractibleAbelian S} (f : V ⟶ W) :
    (weaklyContractibleFreeAbelian S).map f = f.hom := rfl

end AffineIndEtale

end AlgebraicGeometry.Scheme.ProEt
