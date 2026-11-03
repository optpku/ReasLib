/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra.Functor

/-!
# Zeroth homology algebras of chain DGAs

This file exposes zeroth homology as the degree-zero algebra of the canonical graded homology
algebra.  Its map API is inherited functorially from graded homology, so downstream constructions
do not need a separate chosen realization of `H₀`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

namespace Hom

variable {A B C : ChainDGAlgebra.{u, v} R}

end Hom

end ChainDGAlgebra

namespace ChainDGAlgebra.Strict

variable {R : Type u} [CommRing R]

end ChainDGAlgebra.Strict
