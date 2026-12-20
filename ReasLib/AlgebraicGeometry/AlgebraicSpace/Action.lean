/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group

/-!
# Actions of group algebraic spaces

An action of a group algebraic space `G` over an algebraic space `B` is a module
object for `G.X` in the cartesian monoidal slice `Over B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

/-- The category of actions of a group algebraic space over `B`, with `G`-equivariant
morphisms. -/
abbrev Action {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B) :=
  Mod (Over B) G.X

namespace Action

/-- The bundled `G`-action associated to a module object structure on an algebraic
space over `B`. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    (X : Over B) [ModObj G.X X] : Action G where
  X := X

end Action

end AlgebraicGeometry.GroupAlgebraicSpace
