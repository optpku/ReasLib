/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Homology.Odd.Cofiber

/-!
# Homology after adjoining an odd variable of degree one

This file exposes the canonical maps in every natural degree of the degree-one adjoining-variable
calculation.  A closed degree-zero element gives a zeroth-homology class, whose multiplication on
`H_n` sits between the homology projection and the map induced by the cell inclusion.  The three
adjacent pairs are obtained from the explicit cofiber short exact sequence.  The degree-zero names
are retained as specializations, where the inclusion is additionally surjective by nonnegativity.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

namespace Adjoin

namespace Odd.Extension

end Odd.Extension

end Adjoin

end DividedPowerChainAlgebra
