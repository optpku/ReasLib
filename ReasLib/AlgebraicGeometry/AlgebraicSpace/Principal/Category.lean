/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.BaseChange

/-!
# Principal homogeneous spaces under a group algebraic space

The stack in groupoids of principal homogeneous `G_U`-spaces for a group
algebraic space `G` over an algebraic space `B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj MonoidalLeftAction
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

namespace Principal

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- An object of `G`-Principal: a scheme `U` over `S`, a morphism `b : U ⟶ B`, and
a principal homogeneous `G_U`-space. -/
structure Object (G : GroupAlgebraicSpace B) where
  /-- The underlying scheme over `S`. -/
  U : Over S
  /-- The morphism `b : U ⟶ B` of algebraic spaces over `S`. -/
  b : ofOver U ⟶ B
  /-- The principal homogeneous `G_U`-space over `U`. -/
  X : Action (baseChange G b)
  /-- The action `X` is an fpqc `G_U`-torsor in the sense of `IsTorsor`. -/
  isPrincipal : IsTorsor (baseChange G b) X

variable {G : GroupAlgebraicSpace B}

/-- Assemble an object of `G`-Principal from a scheme, a morphism to `B`, and a
principal homogeneous `G_U`-space. -/
def ofTorsor (U : Over S) (b : ofOver U ⟶ B) (X : Action (baseChange G b))
    (hX : IsTorsor (baseChange G b) X) : Object G where
  U := U
  b := b
  X := X
  isPrincipal := hX

/-- Comparison of group objects `G_U` and the pullback of `G_{U'}` along `f`. -/
def groupCompare {ξ ξ' : Object G} (f : ξ.U ⟶ ξ'.U)
    (h : ξ.b = ofOverMap f ≫ ξ'.b) :
    (baseChange G ξ.b).X ⟶
      ((Over.pullback (ofOverMap f)).mapGrp.obj (baseChange G ξ'.b)).X :=
  eqToHom (congrArg (fun t ↦ (Over.pullback t).obj G.X) h) ≫
    ((Over.pullbackComp (ofOverMap f) ξ'.b).app G.X).hom

/-- The identity comparison of slice objects along `id`. -/
def idIso (ξ : Object G) :
    ξ.X.X ≅ (Over.pullback (ofOverMap (𝟙 ξ.U))).obj ξ.X.X :=
  (Over.pullbackId.app ξ.X.X).symm ≪≫
    eqToIso (congrArg (fun t ↦ (Over.pullback t).obj ξ.X.X) (ofOverMap_id ξ.U).symm)

end Principal

end AlgebraicGeometry.GroupAlgebraicSpace
