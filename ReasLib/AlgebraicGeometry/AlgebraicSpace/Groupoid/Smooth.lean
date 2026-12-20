/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Smooth groupoids in algebraic spaces

Groupoid inversion identifies smoothness of the source and target maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A groupoid in algebraic spaces is smooth when its source map is smooth;
equivalently, both its source and target maps are smooth. -/
abbrev Smooth {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    Prop :=
  AlgebraicSpace.Smooth G.s.left

namespace Smooth

/-- The source map of a smooth groupoid is a smooth morphism of algebraic spaces. -/
theorem source {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (h : Smooth G) :
    AlgebraicSpace.Smooth G.s.left :=
  h

end Smooth

end AlgebraicGeometry.GroupoidAlgebraicSpace
