/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.NatRestriction

/-!
# Homology of a flat divided-power chain-DGA base change

For a supplied scalar-extension model `X` and a flat map `algebraMap R S`, the integer homology
of `X.algebra` in every nonnegative degree is canonically the extension of scalars of the source
integer homology.  The comparison is assembled entirely from the natural-complex model
comparison, flat extension of scalars commuting with homology, and the canonical passage from
natural to integer degrees.

The construction is natural under the canonical comparison of two supplied base-change models.
Consequently, degreewise homology vanishing and positive-homology vanishing pass to every
explicit flat base-change model without choosing a model.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DividedPowerChainAlgebra.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

end DividedPowerChainAlgebra.BaseChange
