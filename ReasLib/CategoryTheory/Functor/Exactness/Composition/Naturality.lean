/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Exactness.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of exact-functor composition

Composition of bundled exact functors acts on natural transformations by
left whiskering, right whiskering, and horizontal composition.  This file
provides those 2-cell operations without exposing the full-subcategory
constructor used to bundle them.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

namespace CategoryTheory.ExactFunctor

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]

/-- Left whiskering of a morphism of bundled exact functors. -/
@[stacks 015F "left whiskering of exact natural transformations"]
def whiskerLeft (F : A ⥤ₑ B) {G H : B ⥤ₑ C} (β : G ⟶ H) :
    F.comp G ⟶ F.comp H :=
  ObjectProperty.homMk (P := exactFunctor A C)
    (Functor.whiskerLeft F.obj β.hom)

/-- Right whiskering of a morphism of bundled exact functors. -/
@[stacks 015F "right whiskering of exact natural transformations"]
def whiskerRight {F G : A ⥤ₑ B} (α : F ⟶ G) (H : B ⥤ₑ C) :
    F.comp H ⟶ G.comp H :=
  ObjectProperty.homMk (P := exactFunctor A C)
    (Functor.whiskerRight α.hom H.obj)

/-- Horizontal composition of morphisms of bundled exact functors. -/
@[stacks 015F "horizontal composition of exact natural transformations"]
def hcomp {F G : A ⥤ₑ B} (α : F ⟶ G)
    {H I : B ⥤ₑ C} (β : H ⟶ I) : F.comp H ⟶ G.comp I :=
  ObjectProperty.homMk (P := exactFunctor A C)
    (NatTrans.hcomp α.hom β.hom)

end CategoryTheory.ExactFunctor
