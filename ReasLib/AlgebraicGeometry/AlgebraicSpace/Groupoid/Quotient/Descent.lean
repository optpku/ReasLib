/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Over
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Comparison
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Isom

/-!
# Explicit `[U/R]`-descent data

A descent datum consists of maps into the object and arrow spaces of a groupoid, satisfying
endpoint and cocycle equations. Such data and their morphisms admit explicit refinement
operations and describe objects and morphisms of the fppf quotient stack.
-/

@[expose] public section

-- Exposed constructions reference private proposition-valued laws for their explicit components.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits Opposite
open Functor
open CategoryTheory.CategoryOfElements

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The member `T_i` of an indexed family over `T`, viewed as a scheme over `S`. -/
def coverOver {S : Scheme.{u}} {T : Over S} {ι : Type u} (family : ι → Over T.left) (i : ι) :
    Over S :=
  Over.mk ((family i).hom ≫ T.hom)

/-- The structure morphism `T_i ⟶ T` of a covering member. -/
def coverHom {S : Scheme.{u}} {T : Over S} {ι : Type u} (family : ι → Over T.left) (i : ι) :
    coverOver family i ⟶ T :=
  Over.homMk (family i).hom rfl

/-- `coverHom family i` is the over-morphism induced by `(family i).hom`. -/
theorem coverOver_hom {S : Scheme.{u}} {T : Over S} {ι : Type u}
    (family : ι → Over T.left) (i : ι) :
    coverHom family i = Over.homMk (family i).hom rfl :=
  rfl

/-- The fibre product `T_i ×_T T_j`, viewed as a scheme over `S`. -/
def pairOver {S : Scheme.{u}} {T : Over S} {ι : Type u} (family : ι → Over T.left) (i j : ι) :
    Over S :=
  Over.mk (pullback.fst (family i).hom (family j).hom ≫ (family i).hom ≫ T.hom)

/-- The projection `pr₀ : T_i ×_T T_j ⟶ T_i`. -/
def pr0 {S : Scheme.{u}} {T : Over S} {ι : Type u} (family : ι → Over T.left) (i j : ι) :
    pairOver family i j ⟶ coverOver family i :=
  Over.homMk (pullback.fst (family i).hom (family j).hom) rfl

/-- `pr0` is induced by `pullback.fst`. -/
theorem pairOver_pr0 {S : Scheme.{u}} {T : Over S} {ι : Type u}
    (family : ι → Over T.left) (i j : ι) :
    pr0 family i j = Over.homMk (pullback.fst (family i).hom (family j).hom) rfl :=
  rfl

/-- The triple fibre product `T_i ×_T T_j ×_T T_k`, as `(T_i ×_T T_j) ×_T T_k` over `S`. -/
def tripleOver {S : Scheme.{u}} {T : Over S} {ι : Type u} (family : ι → Over T.left)
    (i j k : ι) : Over S :=
  Over.mk
    (pullback.fst (pullback.fst (family i).hom (family j).hom ≫ (family i).hom)
        (family k).hom ≫
      (pairOver family i j).hom)

/-- The projection `pr₀₁ : T_i ×_T T_j ×_T T_k ⟶ T_i ×_T T_j`. -/
def pr01 {S : Scheme.{u}} {T : Over S} {ι : Type u} (family : ι → Over T.left) (i j k : ι) :
    tripleOver family i j k ⟶ pairOver family i j :=
  Over.homMk
    (pullback.fst (pullback.fst (family i).hom (family j).hom ≫ (family i).hom)
      (family k).hom)
    rfl

/-- Compose two `X`-valued arrows of `G` by transporting the fibre product of `s` and `t`
along `Over.forget B` and applying `G.c`. Later/earlier is `pullback.fst`/`pullback.snd`. -/
def compArrows {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : AlgebraicSpace S} (later earlier : X ⟶ G.R.left)
    (h : later ≫ G.s.left = earlier ≫ G.t.left) : X ⟶ G.R.left :=
  pullback.lift later earlier h ≫
    (PreservesPullback.iso (Over.forget B) G.s G.t).inv ≫ G.c.left

/-- `compArrows` is the composite of the forgetful pullback comparison with `G.c.left`. -/
theorem compArrows_eq {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : AlgebraicSpace S} (later earlier : X ⟶ G.R.left)
    (h : later ≫ G.s.left = earlier ≫ G.t.left) :
    G.compArrows later earlier h =
      pullback.lift later earlier h ≫
        (PreservesPullback.iso (Over.forget B) G.s G.t).inv ≫ G.c.left :=
  rfl

namespace DescentDatum

/-- The identity covering `{T ⟶ T}` as a `PUnit`-indexed family. -/
def identityFamily {S : Scheme.{u}} (T : Over S) : PUnit.{u + 1} → Over T.left :=
  fun _ ↦ Over.mk (𝟙 T.left)

/-- The identity covering member is `T` over `S`. -/
def identityCoverHom {S : Scheme.{u}} (T : Over S) :
    coverOver (identityFamily T) PUnit.unit ⟶ T :=
  Over.homMk (𝟙 T.left) rfl

/-- The pair of the identity covering maps to `T` by `pr₀`. -/
def identityPairHom {S : Scheme.{u}} (T : Over S) :
    pairOver (identityFamily T) PUnit.unit PUnit.unit ⟶ T :=
  Over.homMk (pullback.fst (𝟙 T.left) (𝟙 T.left) ≫ 𝟙 T.left) rfl

/-- Underlying scheme map of a pairwise refinement. -/
def pairMapScheme {S : Scheme.{u}} {T : Over S} {ι ι' : Type u}
    {family : ι → Over T.left} {family' : ι' → Over T.left}
    (α : ι' → ι) (φ : ∀ j, family' j ⟶ family (α j)) (j j' : ι') :
    (pairOver family' j j').left ⟶ (pairOver family (α j) (α j')).left :=
  pullback.map (family' j).hom (family' j').hom (family (α j)).hom (family (α j')).hom
    (φ j).left (φ j').left (𝟙 T.left)
    ((Category.comp_id (family' j).hom).trans (Over.w (φ j)).symm)
    ((Category.comp_id (family' j').hom).trans (Over.w (φ j')).symm)

namespace Hom

end Hom

end DescentDatum

namespace Corresponds

end Corresponds

end AlgebraicGeometry.GroupoidAlgebraicSpace
