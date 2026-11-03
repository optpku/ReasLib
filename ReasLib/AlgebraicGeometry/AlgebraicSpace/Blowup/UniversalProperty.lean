/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.ExceptionalDivisor
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Universal property of blowups of algebraic spaces

The blowup along a closed subspace is final among spaces over the ambient space
on which the inverse image of the center is an effective Cartier divisor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open Blowup

namespace effectiveCartierPullbackOverCategory

end effectiveCartierPullbackOverCategory

end AlgebraicGeometry.AlgebraicSpace
