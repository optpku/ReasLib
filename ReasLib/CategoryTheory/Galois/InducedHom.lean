/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CatCommSq
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Galois.Action
public import Mathlib.CategoryTheory.Galois.Equivalence
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

universe u v u' v' w

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u} [Category.{v} C] [GaloisCategory C]
variable {C' : Type u'} [Category.{v'} C'] [GaloisCategory C']
variable (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
variable (F' : C' ⥤ FintypeCat.{w}) [FiberFunctor F']

/-- The monoid homomorphism obtained by whiskering an automorphism of `F'` along `H`
and conjugating by a fibre isomorphism `t : H ⋙ F' ≅ F`. -/
def inducedMonoidHom (H : C ⥤ C') (t : H ⋙ F' ≅ F) : Aut F' →* Aut F :=
  MonoidHom.comp t.conjAut.toMonoidHom (((whiskeringLeft C C' FintypeCat).obj H).mapAut F')

end CategoryTheory.PreGaloisCategory
