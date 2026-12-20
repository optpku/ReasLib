/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent

/-!
# Equivariant quasi-coherent modules for group-scheme actions

This module specializes quasi-coherent modules on a groupoid scheme to the action groupoid
associated to an action of a group scheme.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory CategoryTheory.MonObj

namespace AlgebraicGeometry.Scheme.QCoh.Equivariant

/-- The action groupoid attached to a group-scheme action. -/
abbrev actionGroupoid {S : Scheme.{u}} (G : Grp (Over S)) (X : GroupScheme.Action G) :
    GroupoidScheme S :=
  GroupoidScheme.ofAction G X

/-- The target map of `actionGroupoid G X` is the action morphism. -/
theorem actionGroupoid_t {S : Scheme.{u}} (G : Grp (Over S)) (X : GroupScheme.Action G) :
    (actionGroupoid G X).t.left = (GroupoidScheme.actionTarget G X).left :=
  rfl

/-- The source map of `actionGroupoid G X` is the projection morphism. -/
theorem actionGroupoid_s {S : Scheme.{u}} (G : Grp (Over S)) (X : GroupScheme.Action G) :
    (actionGroupoid G X).s.left = (GroupoidScheme.actionSource G X).left :=
  rfl

/-- The action map `G ×ₛ X ⟶ X` of a bundled action of a group scheme. -/
abbrev action {S : Scheme.{u}} (G : Grp (Over S)) (X : GroupScheme.Action G) :
    (G.X ⊗ X.X).left ⟶ X.X.left :=
  (GroupoidScheme.actionTarget G X).left

/-- The projection `G ×ₛ X ⟶ X` from the product carrying an action. -/
abbrev projection {S : Scheme.{u}} (G : Grp (Over S)) (X : GroupScheme.Action G) :
    (G.X ⊗ X.X).left ⟶ X.X.left :=
  (GroupoidScheme.actionSource G X).left

namespace System

namespace Hom

end Hom

end System

end AlgebraicGeometry.Scheme.QCoh.Equivariant

namespace AlgebraicGeometry.Scheme.QCoh

namespace Equivariant

end Equivariant

end AlgebraicGeometry.Scheme.QCoh
