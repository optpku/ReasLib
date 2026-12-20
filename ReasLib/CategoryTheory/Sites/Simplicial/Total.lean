/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.CategoryTheory.Sites.PrecoverageSite

/-! Total categories and selected site structures for simplicial diagrams of sites. -/

@[expose] public section

universe u v

open CategoryTheory Opposite

namespace CategoryTheory.SimplicialSites

/-- The opposite Grothendieck category associated to a simplicial diagram of categories. -/
abbrev totalSite (C : SimplexCategory ⥤ Cat.{v, u}) : Type u :=
  (Grothendieck (C ⋙ Cat.opFunctor.{v, u}))ᵒᵖ

/-- The total-category object represented by an object of a specified stage. -/
def ofObj (C : SimplexCategory ⥤ Cat.{v, u}) (n : SimplexCategory) (U : C.obj n) :
    totalSite C :=
  op ⟨n, op U⟩

/-- The simplex degree of an object in the total category. -/
def degree {C : SimplexCategory ⥤ Cat.{v, u}} (U : totalSite C) : SimplexCategory :=
  U.unop.base

/-- The stage object underlying an object in the total category. -/
def obj {C : SimplexCategory ⥤ Cat.{v, u}} (U : totalSite C) : C.obj (degree U) :=
  U.unop.fiber.unop

/-- A total-category morphism from a simplex operator and a stage morphism. -/
def homMk {C : SimplexCategory ⥤ Cat.{v, u}} {U V : totalSite C}
    (φ : degree V ⟶ degree U) (f : obj U ⟶ (C.map φ).toFunctor.obj (obj V)) : U ⟶ V :=
  op ({ base := φ, fiber := op f } : V.unop ⟶ U.unop)

/-- The simplex operator and stage morphism underlying a total-category morphism. -/
def homToPair {C : SimplexCategory ⥤ Cat.{v, u}} {U V : totalSite C} (f : U ⟶ V) :
    Σ φ : degree V ⟶ degree U, obj U ⟶ (C.map φ).toFunctor.obj (obj V) :=
  ⟨f.unop.base, f.unop.fiber.unop⟩

/-- A stage morphism defines a total-category morphism with identity simplex operator. -/
def ofStageMap (C : SimplexCategory ⥤ Cat.{v, u}) (n : SimplexCategory)
    {X Y : C.obj n} (f : X ⟶ Y) : ofObj C n X ⟶ ofObj C n Y :=
  homMk (𝟙 n)
    (f ≫ eqToHom ((congrArg (fun G : C.obj n ⟶ C.obj n ↦ G.toFunctor.obj Y)
      (C.map_id n)).trans (Cat.Hom.id_obj Y)).symm)

/-- A simplicial diagram with site precoverages and continuous structure functors. -/
class IsSiteDiagram (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n)) : Prop where
  /-- Each stage precoverage satisfies the site axioms. -/
  isSite : ∀ n, (J n).IsSite
  /-- Each structure functor preserves the selected precoverage structure. -/
  isContinuous : ∀ {m n : SimplexCategory} (φ : m ⟶ n),
    Functor.Precoverage.IsContinuous (C.map φ).toFunctor (J m) (J n)

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))

end CategoryTheory.SimplicialSites
