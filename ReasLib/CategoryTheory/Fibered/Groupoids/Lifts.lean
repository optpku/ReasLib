/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.UnderLift

/-!
# Action of groupoid-fibred 1-morphisms on lift categories

A 1-morphism `F : X ⟶ Y` of categories fibred in groupoids, together with a commutative
square in the base and a fibre morphism `φ : F(x)|_r ⟶ y`, induces a functor of
fibered lift categories `UnderLift X.p i x ⥤ UnderLift Y.p j y`.
-/

@[expose] public section

universe u v w vS

open CategoryTheory
open scoped Bicategory

noncomputable section

namespace CategoryTheory.FiberedCategoryOver.Groupoids

open _root_.CategoryTheory.Functor
open Fiber

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C}

/-- `Chosen.cartesianFactor` with an explicit hom-lift certificate. -/
def cartesianFactorOf {𝒳 : Type w} [Category.{vS} 𝒳]
    (p : 𝒳 ⥤ C) [p.IsFibered] {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (x : p.Fiber U) {a : 𝒳} (φ : a ⟶ x.1) (h : p.IsHomLift (g ≫ f) φ) :
    a ⟶ (Chosen.reindexObj p f x).1 :=
  @Chosen.cartesianFactor C _ 𝒳 _ p _ U V W f g x a φ h

namespace liftFunctor

end liftFunctor

end CategoryTheory.FiberedCategoryOver.Groupoids
