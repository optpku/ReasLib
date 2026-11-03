/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.GeometricallyIrreducible.LinearForm
import StacksCheckRecall

@[expose] public section

open scoped BigOperators

universe u

/- Lemma 37.32.1: if the coordinates, a linear form with coefficients `g`, and a
`k`-linear combination of the coefficients are jointly algebraically independent over `k`,
then the rational function field over `K` is geometrically irreducible over the field generated
over `k` by the coordinates and the linear form. -/

