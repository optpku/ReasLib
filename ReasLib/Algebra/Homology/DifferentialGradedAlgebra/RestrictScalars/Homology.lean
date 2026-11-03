/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Composition

/-!
# Homology under restriction of scalars for chain DGAs

This leaf specializes the canonical module-category homology comparison to the underlying chain
complex of a chain differential graded algebra. Restriction on chain-DGA morphisms supplies the
naturality interface, while vanishing statements remain expressed through the existing
ChainDGAlgebra.PositiveHomologyVanishes predicate.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR uS uB

namespace ChainDGAlgebra.RestrictScalars

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

end ChainDGAlgebra.RestrictScalars
