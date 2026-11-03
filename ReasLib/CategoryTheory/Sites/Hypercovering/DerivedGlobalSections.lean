/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.DerivedAdjunction
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.DerivedGlobalSections

/-!
# Derived global-sections comparison for a hypercovering of an object

A hypercovering `K` of an object `X`, viewed as a terminal hypercovering on the
slice site `J.over X`, supplies a Leray identification
`Ra_* ⋙ RΓ(X, -) ≅ RΓ((C / K)_total, -)` and the canonical comparison
`RΓ(X, -) ⟶ a⁻¹ ⋙ RΓ((C / K)_total, -)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor ComplexShape

open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C]
variable [h_pb : HasPullbacks C]
include h_pb
variable (J : GrothendieckTopology C) (X : C) 
variable [HasSheafify (J.over X) AddCommGrpCat.{max w u v}]

variable [HasGlobalSectionsFunctor (J.over X) AddCommGrpCat.{max w u v}]

end CategoryTheory.Hypercovering
