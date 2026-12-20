/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange

/-! # Graded pullback and relative projective quadruple comparisons -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

namespace AlgebraPullback

variable {S : Scheme.{u}} {X X' : AlgebraicSpace S} {g : X' ⟶ X}
variable {𝒜}  {𝒜'} 

end AlgebraPullback

/-- The morphism `ofOver T ⟶ X` associated to a `T`-point of an algebraic space. -/
def pointHom {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}
    (t : X.functorOfPoints.obj (op T)) : ofOver T ⟶ X :=
  yonedaEquiv.symm t

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
