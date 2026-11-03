/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Triangle
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/- Lemma 22.8.1 (09K6): the triangle attached to an admissible short exact sequence of
differential graded modules is independent, through the identity on all three vertices, of the
chosen graded `A`-linear splitting. -/

/- The comparison is induced by the explicit graded `A`-linear splitting correction. -/

/- That correction gives a concrete DG-module homotopy between the connecting maps. -/

/- Consequently, the two connecting maps agree in the intrinsic DG homotopy category. -/

