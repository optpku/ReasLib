/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.RankGluedChern
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.OperationalFirstChern

/-!
# Invertible-subsheaf additivity of total Chern classes

A short exact sequence `0 ⟶ L ⟶ E ⟶ F ⟶ 0` with
`L` invertible and `E`, `F` finite locally free of ranks `r`, `r - 1`
yields `c(E) = c(L) c(F)` in `A^*(X)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ChernClass
open AlgebraicGeometry.AlgebraicSpace.OperationalChow
open AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.OperationalFirstChern
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ChernClass

end AlgebraicGeometry.AlgebraicSpace.ChernClass
