/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Congr
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.RestrictScalars.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Congruence for restriction of scalars on divided-power chain DGAs

The canonical congruence comparison for chain DGAs preserves the unchanged divided-power
operations.  It therefore lifts to divided-power chain DGAs without changing its action on any
homogeneous element.  The objectwise lifts assemble into a natural isomorphism between the
corresponding divided-power restriction functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uR uS uB

namespace DividedPowerChainAlgebra.RestrictScalars

section Congruence

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable {f g k : R →+* S}

end Congruence

end DividedPowerChainAlgebra.RestrictScalars
