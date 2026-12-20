/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent.Pullback

/-!
# Pullback of equivariant quasi-coherent sheaves

An equivariant morphism `f : X ⟶ Y` of algebraic spaces with `G`-action induces a functor
from quasi-coherent `G`-equivariant sheaves on `Y` to those on `X`, by
`(F, α) ↦ (f* F, (1_G × f)* α)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.QCoh.Equivariant

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)

/-- The underlying algebraic-space morphism `1_G × f` induced by an equivariant morphism
`f`. -/
def oneProd {X Y : GroupAlgebraicSpace.Action G} (f : X ⟶ Y) :
    (G.X ⊗ X.X).left ⟶ (G.X ⊗ Y.X).left :=
  (GroupoidAlgebraicSpace.ofActionArrow G f).left

end AlgebraicGeometry.AlgebraicSpace.QCoh.Equivariant
