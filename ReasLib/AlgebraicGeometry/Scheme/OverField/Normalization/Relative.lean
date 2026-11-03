/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.FiniteType

/-!
# Relative normalization of schemes over a field

This module records finiteness of relative normalization for locally algebraic schemes over a
field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField.RelativeNormalization

variable {k : Type u} [Field k]

end AlgebraicGeometry.SchemeOverField.RelativeNormalization
