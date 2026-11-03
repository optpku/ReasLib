/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.PoincareDuality.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory

universe u

/- Proposition 50.20.4: a nonempty smooth proper equidimensional scheme over a field admits
 a top-degree de Rham trace whose cup-trace pairings are perfect in every integer degree. -/

/- Proposition 50.20.4: any two perfect traces differ by precomposition with multiplication
 by a global-function unit. -/

