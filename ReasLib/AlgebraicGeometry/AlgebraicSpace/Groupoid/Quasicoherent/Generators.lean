/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Small generating families of equivariant quasi-coherent modules

If the source and target of a groupoid in algebraic spaces are flat, there is a
small family of objects of the equivariant quasi-coherent category such that every
object is the directed colimit of its submodules isomorphic to a family member.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.QCoh

end AlgebraicGeometry.GroupoidAlgebraicSpace.QCoh
