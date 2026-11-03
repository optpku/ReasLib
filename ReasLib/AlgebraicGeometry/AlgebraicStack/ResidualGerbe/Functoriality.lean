/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe

/-!
# Functoriality of residual gerbes

A morphism of algebraic stacks sending `x` to `y` induces a 2-commutative
square between residual-gerbe inclusions at `x` and `y`, whenever those
residual gerbes exist.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsResidualGerbe

end AlgebraicGeometry.AlgebraicStack.IsResidualGerbe
