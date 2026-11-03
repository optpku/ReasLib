/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Restrict
public import ReasLib.CategoryTheory.Monoidal.Cartesian.FreeAction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient

/-! Algebraic-space quotients and torsors associated to free group actions. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj MonoidalLeftAction

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
variable (G : GroupAlgebraicSpace B) (X : GroupAlgebraicSpace.Action G)

end AlgebraicGeometry.GroupoidAlgebraicSpace

namespace AlgebraicGeometry.GroupAlgebraicSpace.Action

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
variable (G : GroupAlgebraicSpace B) (X : Action G)

end AlgebraicGeometry.GroupAlgebraicSpace.Action
