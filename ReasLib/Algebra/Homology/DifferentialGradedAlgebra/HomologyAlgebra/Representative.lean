/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra

/-!
# Representatives of nonnegative homology classes

This file exposes reusable choices of cycle representatives for the canonical Mathlib homology
modules of a chain DGA. It also provides finite-support assembly maps from closed even chain
values to the corresponding even homology classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

/-- A selected cycle representing a class in canonical nonnegative homology. -/
@[stacks 09PK "infrastructure: cycle representatives for homology"]
noncomputable def homologyCycleRepresentative (A : ChainDGAlgebra.{u, v} R) (n : ℕ) :
    A.homologyPiece n → A.cycles (n : ℤ) :=
  Function.surjInv <|
    (ModuleCat.epi_iff_surjective (A.homologyπ (n : ℤ))).mp inferInstance

/-- A normalized selected cycle representing a class in canonical nonnegative homology. The
subtraction of the selected representative of zero makes the section preserve zero, which is
needed when applying it componentwise to an external direct sum. -/
noncomputable def selectedHomologyCycle (A : ChainDGAlgebra.{u, v} R) (n : ℕ)
    (x : A.homologyPiece n) : A.cycles (n : ℤ) :=
  A.homologyCycleRepresentative n x - A.homologyCycleRepresentative n 0

end ChainDGAlgebra
