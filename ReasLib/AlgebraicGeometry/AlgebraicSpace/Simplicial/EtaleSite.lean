/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.PrecoverageSite
public import ReasLib.CategoryTheory.Sites.ExactMorphismOfSites
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallToBig
public import ReasLib.CategoryTheory.Sites.Simplicial.SliceAugmentation
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Spaces-étale total site of a simplicial algebraic space

Objects of `SpacesEtale U` are algebraic spaces étale over some stage `U.obj n`.
A morphism is a commutative square: a simplex operator together with a map of
algebraic spaces over the corresponding structure map of `U`. Coverings are the
identity-degree étale covers.
-/

set_option backward.privateInPublic true

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialObject
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

/-- An object of the spaces-étale site of a simplicial algebraic space `U`: an
algebraic space étale over some stage `U.obj n`. -/
structure SpacesEtale.Obj {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S)) where
  /-- The simplicial degree `n` such that the object lives over `U.obj n`. -/
  index : SimplexCategoryᵒᵖ
  /-- An algebraic space étale over `U.obj index`. -/
  obj : spacesEtaleSite (U.obj index)

namespace SpacesEtale

variable {S : Scheme.{u}} {U : SimplicialObject (AlgebraicSpace S)}

/-- A morphism `Y ⟶ Z` in `Obj U` is a commutative square: a simplex
operator `φ : Z.index.unop ⟶ Y.index.unop` and a map of algebraic spaces
`Y.obj.left ⟶ Z.obj.left` over `U.map φ.op`. -/
structure Hom (Y Z : Obj U) where
  /-- The underlying simplex operator `φ : Z.index.unop ⟶ Y.index.unop`. -/
  simplex : Z.index.unop ⟶ Y.index.unop
  /-- The map of algebraic spaces `Y.obj.left ⟶ Z.obj.left`. -/
  hom : Y.obj.left ⟶ Z.obj.left
  /-- The square commutes: `hom ≫ Z.obj.hom = Y.obj.hom ≫ U.map simplex.op`. -/
  w : hom ≫ Z.obj.hom = Y.obj.hom ≫ U.map simplex.op

/-- The object of `Obj U` given by an étale algebraic space over `U.obj n`. -/
def ofStage (n : SimplexCategoryᵒᵖ) (V : spacesEtaleSite (U.obj n)) : Obj U where
  index := n
  obj := V

/-- The simplicial degree of `ofStage n V` is `n`. -/
theorem ofStage_index (n : SimplexCategoryᵒᵖ) (V : spacesEtaleSite (U.obj n)) :
    (ofStage n V).index = n :=
  rfl

/-- The underlying étale object of `ofStage n V` is `V`. -/
theorem ofStage_obj (n : SimplexCategoryᵒᵖ) (V : spacesEtaleSite (U.obj n)) :
    (ofStage n V).obj = V :=
  rfl

/-- Build a morphism of `Obj U` from a commutative square. -/
def homMk {Y Z : Obj U} (simplex : Z.index.unop ⟶ Y.index.unop)
    (hom : Y.obj.left ⟶ Z.obj.left)
    (w : hom ≫ Z.obj.hom = Y.obj.hom ≫ U.map simplex.op) : Hom Y Z where
  simplex := simplex
  hom := hom
  w := w

/-- The simplex operator of `homMk simplex hom w` is `simplex`. -/
theorem homMk_simplex {Y Z : Obj U} (simplex : Z.index.unop ⟶ Y.index.unop)
    (hom : Y.obj.left ⟶ Z.obj.left)
    (w : hom ≫ Z.obj.hom = Y.obj.hom ≫ U.map simplex.op) :
    (homMk simplex hom w).simplex = simplex :=
  rfl

/-- The underlying map of `homMk simplex hom w` is `hom`. -/
theorem homMk_hom {Y Z : Obj U} (simplex : Z.index.unop ⟶ Y.index.unop)
    (hom : Y.obj.left ⟶ Z.obj.left)
    (w : hom ≫ Z.obj.hom = Y.obj.hom ≫ U.map simplex.op) :
    (homMk simplex hom w).hom = hom :=
  rfl

end SpacesEtale

namespace SpacesEtale

variable {S : Scheme.{u}} {U : SimplicialObject (AlgebraicSpace S)}

end SpacesEtale

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

variable {X : AlgebraicSpace S} (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
