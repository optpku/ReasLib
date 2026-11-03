/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Slice
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.DerivedAdjunction

/-!
# Derived adjunctions for hypercoverings of an object

The terminal hypercovering on the slice site induces exact inverse image,
unbounded derived inverse and direct images, their adjunction, and its unit.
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
