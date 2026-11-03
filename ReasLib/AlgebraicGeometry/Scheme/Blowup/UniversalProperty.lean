/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic

/-!
# The categorical universal property of a blowup

A blowup is the terminal scheme over its base among those on which the pulled-back center is an
effective Cartier divisor.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace effectiveCartierPullbackOverCategory

end effectiveCartierPullbackOverCategory

end AlgebraicGeometry
