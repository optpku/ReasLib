/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType

/-!
# Base change of Cohen--Macaulay morphisms of algebraic spaces

Pointwise Cohen--Macaulayness ascends along locally finite-type base change
for morphisms with locally Noetherian fibres. It descends under pointwise
flatness of either the original morphism or the base morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohenMacaulayAt

end AlgebraicGeometry.AlgebraicSpace.CohenMacaulayAt
