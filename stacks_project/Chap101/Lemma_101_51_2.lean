/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe.Factorization
import StacksCheckRecall

/-!
# Factorization through residual gerbes

A morphism from a reduced algebraic stack whose image on points is contained in
`{x}` factors through the residual gerbe at `x` when the target is decent or
locally Noetherian and its canonical inertia projection is quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open Groupoids.Hom

open scoped Bicategory

universe u

/- Lemma 101.51.2: A reduced-source morphism whose point-image is contained in
`{x}` factors through a residual gerbe at `x` when the target is decent or locally
Noetherian and its canonical inertia projection is quasi-compact. -/

