/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation

/-!
# Conditions for extending sheaves from scheme subcategories

This module packages the affine-open, finite-presentation, sheaf, and
directed-affine-limit conditions that occur when a presheaf on a full
subcategory of `Over S` is extended to all schemes over `S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty

universe u v w

namespace AlgebraicGeometry

namespace Scheme.Over

/-- An object of `Over S` has an affine-open factorization with a locally
finitely presented map to that affine open. -/
def HasAffinePresentation {S : Scheme.{u}} (X : Over S) : Prop :=
  ∃ U : S.Opens, IsAffineOpen U ∧
    ∃ g : X.left ⟶ (U : Scheme.{u}), LocallyOfFinitePresentation g ∧
      g ≫ U.ι = X.hom

end Scheme.Over

namespace Scheme.Over.Extension

/-- A full subcategory of `Over S` contains affine opens of its objects, up to
isomorphism over `S`. -/
def ContainsAffineOpens {S : Scheme.{u}} (C : ObjectProperty (Over S)) : Prop :=
  ∀ (X : C.FullSubcategory) (U : Scheme.Opens (X.obj : Over S).left), IsAffineOpen U →
    ∃ Y : C.FullSubcategory, Nonempty (Over.mk (U.ι ≫ X.obj.hom) ≅ Y.obj)

/-- A full subcategory of `Over S` contains affine schemes of finite
presentation over affine opens of `S`, up to isomorphism over `S`. -/
def ContainsFinitelyPresentedAffines {S : Scheme.{u}}
    (C : ObjectProperty (Over S)) : Prop :=
  ∀ (U : S.Opens), IsAffineOpen U →
    ∀ (V : Scheme.{u}) [IsAffine V] (g : V ⟶ (U : Scheme.{u})),
      LocallyOfFinitePresentation g →
        ∃ Y : C.FullSubcategory, Nonempty (Over.mk (g ≫ U.ι) ≅ Y.obj)

/-- A presheaf on a full subcategory of `Over S` satisfies the Zariski sheaf
condition for every Zariski-covering family internal to that subcategory. -/
def IsZariskiSheaf {S : Scheme.{u}}
    (C : ObjectProperty (Over S)) (F : C.FullSubcategoryᵒᵖ ⥤ Type v) : Prop :=
  ∀ {ι : Type w} {X : C.FullSubcategory} (U : ι → C.FullSubcategory)
    (f : ∀ i, U i ⟶ X),
      Presieve.ofArrows (fun i ↦ (U i).obj) (fun i ↦ (f i).hom) ∈
        (Scheme.zariskiTopology.over S).toPrecoverage X.obj →
      Presieve.IsSheafFor F (Presieve.ofArrows U f)

/-- A presheaf on a full subcategory of `Over S` preserves directed limits of
affine schemes whose stages and limit lie in that subcategory.

This is the thin full-subcategory specialization of
`Scheme.Over.PreservesDirectedAffineLimits`: the limit is tested after the
inclusion `C.ι` into `Over S`.  The restriction bridge to an over-presheaf is
`preservesDirectedAffineLimits_of_iso`; it becomes an equivalence when `C`
contains every affine object up to isomorphism, by
`preservesDirectedAffineLimits_iff_of_contains_affines` below.
-/
def PreservesDirectedAffineLimits {S : Scheme.{u}}
    (C : ObjectProperty (Over S)) (F : C.FullSubcategoryᵒᵖ ⥤ Type v) : Prop :=
  ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ C.FullSubcategory) (c : Cone D),
      IsLimit ((C.ι).mapCone c) →
      (∀ i : I, IsAffine ((D.obj i).obj : Over S).left) →
      IsAffine (c.pt.obj : Over S).left →
      Nonempty (IsColimit (F.mapCocone c.op))

end Scheme.Over.Extension

end AlgebraicGeometry
