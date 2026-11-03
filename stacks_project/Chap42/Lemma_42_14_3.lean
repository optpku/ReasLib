/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.Composition

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- The composite of flat scheme morphisms is flat. -/
#check (AlgebraicGeometry.Flat.comp :
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [Flat g], Flat (f ≫ g))

/- Relative dimensions add under composition when the first morphism is flat. -/

/- Lemma 42.14.3: for flat morphisms of relative dimensions `r` and `s`, successive
pullback of cycles equals pullback along their composite after the canonical degree transport. -/

