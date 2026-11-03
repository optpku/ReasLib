/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative

/-!
# Homology of the natural restriction of a chain DGA

This leaf lifts the generic comparison for a nonnegative integer-indexed chain complex to chain
DGAs.  The owner is independent of Tate resolutions, divided powers, and Koszul complexes, so
all three constructions can compare their natural and integer homology through the same API.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

end ChainDGAlgebra
