/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.CategoryTheory.Sites.Simplicial
import Mathlib.Tactic.CrossRefAttribute

/-!
# Modules over simplicial ring sheaves

A simplicial sheaf of commutative rings on a site determines a sheaf of rings on the simplicial
site and hence a canonical category of module sheaves.  These are library owners rather than
Chapter 21 presentation artifacts.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Uncurrying degree and site variables gives the ring-presheaf functor on the simplicial site. -/
@[stacks 09D1 "associated simplicial ring presheaf functor"]
def ringPresheafFunctor :
    SimplicialObject (Sheaf J CommRingCat.{w}) ⥤
      ((SimplexCategory × C)ᵒᵖ ⥤ CommRingCat.{w}) :=
  presheafFunctor J CommRingCat.{w}

/-- The ring-valued presheaf on the simplicial site associated to a simplicial ring sheaf. -/
@[stacks 09D1 "associated simplicial ring presheaf"]
abbrev ringPresheaf (A : SimplicialObject (Sheaf J CommRingCat.{w})) :=
  (ringPresheafFunctor (J := J)).obj A

/-- A map of simplicial ring sheaves induces a map of their associated ring presheaves. -/
@[stacks 09D1 "associated simplicial ring presheaf map"]
abbrev ringPresheafMap
    {A B : SimplicialObject (Sheaf J CommRingCat.{w})} (α : A ⟶ B) :
    ringPresheaf A ⟶ ringPresheaf B :=
  (ringPresheafFunctor (J := J)).map α

set_option quotPrecheck false in
scoped[SimplicialSite] notation:max "Mod(" A:arg "•)" =>
  CategoryTheory.SimplicialSite.ModuleCat A

end CategoryTheory.SimplicialSite
