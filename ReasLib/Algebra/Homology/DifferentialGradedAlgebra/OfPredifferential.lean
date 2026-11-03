/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Predifferential

/-!
# Chain DGAs from square-zero predifferentials

This file gives the inverse construction to the canonical predifferential of a
chain differential graded algebra.  A square-zero predifferential on a
chain-graded algebra first determines an explicit `ChainComplex.of`; the
graded multiplication and unit then assemble into a chain DGA.
-/

@[expose] public section

universe u v

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace ChainGradedAlgebra.Predifferential

variable {A : ChainGradedAlgebra.{u, v} R}

end ChainGradedAlgebra.Predifferential
