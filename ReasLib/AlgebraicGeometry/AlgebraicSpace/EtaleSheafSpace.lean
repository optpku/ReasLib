/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.Logic.Small.Defs
public import ReasLib.CategoryTheory.Sites.Topos.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RestrictionTopos

/-!
# Algebraic space associated to an étale sheaf of sets

A sheaf of sets `F` on `Y_étale` determines a functor of points whose value on a
scheme `T` over `S` is the type of pairs `(y, s)` with `y : T ⟶ Y` over `S` and
`s ∈ Γ(T, y_small⁻¹ F)`. Under a smallness hypothesis this functor is an algebraic
space étale over `Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
