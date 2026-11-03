/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidualSpace

/-!
# Residual spaces of algebraic spaces

A residual space of an algebraic space `X` at a point `x` is a monomorphism
`Z ⟶ X` from a reduced, locally Noetherian singleton algebraic space whose
image on points is `{x}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

