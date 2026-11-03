/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived.Category
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Additive
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition

/-!
# Restriction of derived module sheaves to slices
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe z u v w

namespace SheafOfModules.Derived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J RingCat.{w})

/-- Restriction of module sheaves along a morphism between slice bases. -/
abbrev restriction {U V : C} (f : V ⟶ U) :
    SheafOfModules.{z} (O.over U) ⥤ SheafOfModules.{z} (O.over V) :=
  SheafOfModules.overMap O f

/-- The composite of the slice functors associated to two arrows is continuous. -/
instance overMap_comp_isContinuous {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
    (Over.map g ⋙ Over.map f).IsContinuous (J.over W) (J.over U) :=
  Functor.isContinuous_comp (Over.map g) (Over.map f) (J.over W) (J.over V) (J.over U)

/-- The ring-sheaf morphism inducing slice restriction is the inverse canonical comparison. -/
abbrev restrictionRingHom {U V : C} (f : V ⟶ U) :
    O.over V ⟶ ((Over.map f).sheafPushforwardContinuous RingCat.{w}
      (J.over V) (J.over U)).obj (O.over U) :=
  (Sheaf.pushforwardOverMapIso O f).inv

/-- Sequential slice restrictions identify with pushforward along the composite slice functor. -/
def restrictionCompPushforward {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
    restriction.{z} O f ⋙ restriction O g ≅
      SheafOfModules.pushforward (F := Over.map g ⋙ Over.map f)
        (restrictionRingHom O g ≫
          ((Over.map g).sheafPushforwardContinuous RingCat.{w}
            (J.over W) (J.over V)).map (restrictionRingHom O f)) :=
  SheafOfModules.pushforwardComp (restrictionRingHom O g) (restrictionRingHom O f)

/-- Restriction first to a slice and then along a slice arrow equals direct restriction. -/
def restrictionIteratedIso {U V : C} (f : V ⟶ U) :
    (Localization.restriction O U : SheafOfModules.{z} O ⥤ _) ⋙ restriction O f ≅
      Localization.restriction O V :=
  SheafOfModules.overFunctorMap O f

variable [abelianOver : ∀ U : C, Abelian (SheafOfModules.{z} (O.over U))]

variable [abelian : Abelian (SheafOfModules.{z} O)]

end SheafOfModules.Derived
