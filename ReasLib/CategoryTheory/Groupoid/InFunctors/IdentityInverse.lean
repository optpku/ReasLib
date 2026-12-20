/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Groupoid.InFunctors

/-!
# Identity and inverse morphisms of a groupoid in functors

Identity and inverse natural transformations are characterized by the groupoid
laws on generalized arrows and are uniquely determined by those laws.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

/-- A morphism of functors `e' : G.U ⟶ G.R` is an identity if it sends each object
to an identity arrow of the fibre groupoid determined by `G.s`, `G.t`, and `G.c`. -/
def IsIdentity (G : GroupoidInFunctors C) (e' : G.U ⟶ G.R) : Prop :=
  e' ≫ G.s = 𝟙 G.U ∧
    e' ≫ G.t = 𝟙 G.U ∧
      (∀ {W : C ⥤ Type w} (a : W ⟶ G.R)
          (h : a ≫ G.s = ((a ≫ G.s) ≫ e') ≫ G.t),
          G.compose a ((a ≫ G.s) ≫ e') h = a) ∧
        ∀ {W : C ⥤ Type w} (a : W ⟶ G.R)
          (h : ((a ≫ G.t) ≫ e') ≫ G.s = a ≫ G.t),
          G.compose ((a ≫ G.t) ≫ e') a h = a

/-- A morphism of functors `i' : G.R ⟶ G.R` is an inverse if it sends each arrow
to an inverse arrow of the fibre groupoid determined by `G.s`, `G.t`, and `G.c`. -/
def IsInverse (G : GroupoidInFunctors C) (i' : G.R ⟶ G.R) : Prop :=
  i' ≫ G.s = G.t ∧
    i' ≫ G.t = G.s ∧
      (∀ {W : C ⥤ Type w} (a : W ⟶ G.R)
          (h : a ≫ G.s = (a ≫ i') ≫ G.t),
          G.compose a (a ≫ i') h = (a ≫ G.t) ≫ G.e) ∧
        ∀ {W : C ⥤ Type w} (a : W ⟶ G.R)
          (h : (a ≫ i') ≫ G.s = a ≫ G.t),
          G.compose (a ≫ i') a h = (a ≫ G.s) ≫ G.e

end CategoryTheory.GroupoidInFunctors
