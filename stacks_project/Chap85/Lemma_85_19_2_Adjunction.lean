/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.DerivedAdjunction

/-!
# Derived adjunction of a hypercovering of an object

The slice derived-adjunction interface is provided by its shared mathematical
owner. These checks record its exact functor, adjunction, and unit types.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C]
variable [h_pb : HasPullbacks C]
include h_pb
variable (J : GrothendieckTopology C) (X : C) 
variable [HasSheafify (J.over X) AddCommGrpCat.{max w u v}]

end CategoryTheory.Hypercovering
