/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Locally finitely presented groupoids in algebraic spaces

Groupoid inversion identifies local finite presentation of the source and target maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A groupoid in algebraic spaces is locally of finite presentation when its source map is
locally of finite presentation; equivalently, both its source and target maps are locally of finite presentation. -/
abbrev LocallyOfFinitePresentation {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    Prop :=
  AlgebraicSpace.LocallyOfFinitePresentation G.s.left

namespace LocallyOfFinitePresentation

end LocallyOfFinitePresentation

end AlgebraicGeometry.GroupoidAlgebraicSpace
