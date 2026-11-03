/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Triangle
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/- Equation 22.8.1.1 (09K7): a chosen graded `A`-linear splitting of an admissible short exact
sequence of differential graded modules determines the displayed triangle
`K ⟶ L ⟶ M ⟶ K[1]` in the intrinsic DG homotopy category. -/

/- Its third arrow is represented by the explicit connecting DG-module morphism. -/

/- Admissibility is short exactness together with the existence of such a graded `A`-linear
splitting. -/

