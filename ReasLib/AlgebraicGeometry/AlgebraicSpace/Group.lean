/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianMonoidal

/-! Internal group objects in slices of algebraic spaces. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry

/-- A group algebraic space over `B` is an internal group object in `Over B`. -/
abbrev GroupAlgebraicSpace {S : Scheme.{u}} (B : AlgebraicSpace S) : Type (u + 1) :=
  Grp (Over B)

namespace GroupAlgebraicSpace

/-- Scheme-valued points of an internal group object form a group. -/
instance schemePoints_group {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (T : Over S) (t : AlgebraicSpace.ofOver T ⟶ B) :
    Group (Over.mk t ⟶ G.X) :=
  Hom.group

end GroupAlgebraicSpace

end AlgebraicGeometry
