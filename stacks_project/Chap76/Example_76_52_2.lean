/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Relative.OverField
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open DerivedCategory.TStructure

universe u

/- Example 76.52.2 (1): over a field, an object of `D(𝒪_X)` on an algebraic space of
finite presentation over `k` is `k`-perfect if and only if it is bounded and
pseudo-coherent. -/

/- Example 76.52.2 (2): over a field, an object of `D(𝒪_X)` on an algebraic space of
finite presentation over `k` is `k`-perfect if and only if it lies in
`t.bounded ⊓ cohomologyIn (SheafOfModules.isCoherent (structureSheaf X))`. This is a
relative condition and does not assert perfectness on every fibre. -/

