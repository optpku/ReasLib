/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent

/-!
# Equivariant quasi-coherent sheaves on algebraic spaces

A quasi-coherent `G`-equivariant sheaf on an algebraic space with `G`-action is a
quasi-coherent module on the associated action groupoid.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh.Equivariant

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- The action map `G ×_B X ⟶ X` of a bundled action of a group algebraic space. -/
abbrev action (G : GroupAlgebraicSpace B) (X : GroupAlgebraicSpace.Action G) :
    (G.X ⊗ X.X).left ⟶ X.X.left :=
  (GroupoidAlgebraicSpace.ofAction G X).t.left

/-- The projection `G ×_B X ⟶ X` from the product carrying an action. -/
abbrev projection (G : GroupAlgebraicSpace B) (X : GroupAlgebraicSpace.Action G) :
    (G.X ⊗ X.X).left ⟶ X.X.left :=
  (GroupoidAlgebraicSpace.ofAction G X).s.left

end AlgebraicGeometry.AlgebraicSpace.QCoh.Equivariant

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

namespace Equivariant

end Equivariant

end AlgebraicGeometry.AlgebraicSpace.QCoh
