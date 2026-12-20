/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

/-!
# Categorical commutative squares as pseudopullback cones

This module is the bridge between mathlib's ordinary-category presentation
`CatCommSqOver F G X` and the bicategorical walking-cospan presentation in `Cat`.

It contains only the interpretation of squares, its field computations, and its functoriality.
The explicit categorical pullback comparison belongs to `CategoricalPullback.CatCommSqOver`;
bilimit criteria and selected pullback models belong to higher modules.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Limits.CategoricalPullback.CatCommSqOver

variable {X : Type u} [Category.{v} X]
variable {A : Type u} [Category.{v} A]
variable {B : Type u} [Category.{v} B]
variable {C : Type u} [Category.{v} C]
variable {F : A ⥤ C} {G : B ⥤ C}

/-- A categorical commutative square over `F` and `G`, viewed as the readable
pseudopullback-cone presentation in the bicategory `Cat`. -/
def toPseudoPullbackCone (P : CatCommSqOver F G X) :
    Bicategory.PseudoPullbackCone F.toCatHom G.toCatHom where
  pt := Cat.of X
  fst := P.fst.toCatHom
  snd := P.snd.toCatHom
  iso := Cat.Hom.isoMk P.iso

namespace Implementation

end Implementation

/- Data audit (mathlib 4.32): `toPseudoPullbackCone` reports only `propext`,
`Classical.choice`, and `Quot.sound`. `toPseudoConeFunctor` additionally reports `sorryAx`,
confined to the Prop-valued modification naturality and functor identity/composition laws; its
object and component data are the explicit constructions above. -/

end Limits.CategoricalPullback.CatCommSqOver

end CategoryTheory
