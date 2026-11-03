/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Arrow
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FiniteOrder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening
import StacksCheckRecall

open CategoryTheory

universe u

/- Definition 76.9.1 (1): a thickening is a closed subspace whose associated
topological spaces agree. -/

/- Definition 76.9.1 (2): a first-order thickening has square-zero defining
ideal sheaf. -/

/- Definition 76.9.1 (3): a finite-order thickening has nilpotent defining
ideal sheaf. -/

/- Definition 76.9.1 (4): an `n`th-order thickening has defining ideal sheaf
whose `(n + 1)`st power is zero. -/

/- Definition 76.9.1 (5): a morphism of thickenings is a commutative square of
morphisms of algebraic spaces. -/

/- Definition 76.9.1 (6): thickenings over an algebraic space `B` and their
morphisms form the analogous arrow category in algebraic spaces over `B`. -/

