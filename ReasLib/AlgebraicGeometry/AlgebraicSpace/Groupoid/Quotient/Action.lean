/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action

/-!
# Action groupoids and quotient stacks

This module re-exports the internal groupoid of a group algebraic space acting on an
algebraic space, with arrows from `x` to `g x` given by pairs `(g, x)`.
It also re-exports the canonical fppf quotient stack construction for groupoids
in algebraic spaces, obtained by stackifying the fibered category of their scheme points.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Action

end AlgebraicGeometry.GroupAlgebraicSpace.Action
