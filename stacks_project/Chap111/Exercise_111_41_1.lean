/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.LineCohomology
import StacksCheckRecall

/-!
# Exercise 111.41.1

Čech cohomology of the structure sheaf on the affine line with doubled origin, and extensions
realizing every coverwise class as the connecting value of the unit section.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.DoubledOrigin CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry LaurentPolynomial

universe u

/- Exercise 111.41.1 (1): Both overlap coordinates are sent to the same Laurent coordinate.
The negative powers give a basis of the degree-one Čech cohomology of the two-chart cover. -/

/- Exercise 111.41.1 (2): Every coverwise class is the boundary of the unit section for a short
exact extension of the structure module by itself. -/

