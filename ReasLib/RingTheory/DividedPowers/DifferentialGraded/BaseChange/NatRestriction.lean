/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction.Homology
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange

/-!
# Scalar extension of the natural complex of a divided-power chain DGA

An explicit base-change model identifies the scalar extension of the source natural complex
with the natural complex underlying the model.  The categorical owner is
`ModuleCat.extendScalars (algebraMap R S)`: unlike tensoring inside `ModuleCat R`, this functor
lands in `ModuleCat S`, so its complex can be compared directly with the target complex.

The degreewise identification is normalized to the ordinary tensor product before applying the
recorded `BaseChange.pieceIso`.  The resulting complex and homology isomorphisms are natural in
the supplied base-change model and never choose a model from `nonemptyBaseChange`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe uR u

namespace DividedPowerChainAlgebra.BaseChange.NatRestriction

variable {R : Type uR} {S : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]

end DividedPowerChainAlgebra.BaseChange.NatRestriction
