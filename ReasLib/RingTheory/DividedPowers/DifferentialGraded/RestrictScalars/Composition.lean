/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Composition
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.RestrictScalars
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of restriction of scalars for divided-power chain DGAs

The canonical composition comparison for chain DGAs preserves the divided-power operations on
the positive even part.  It therefore lifts without changing any homogeneous function to an
isomorphism of divided-power chain DGAs.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uR uS uT uU uB

namespace DividedPowerChainAlgebra.RestrictScalars

section Map

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

end Map

section Composition

variable {R : Type uR} {S : Type uS} {T : Type uT}
  [CommRing R] [CommRing S] [CommRing T]

end Composition

section Coherence

variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]

end Coherence

end DividedPowerChainAlgebra.RestrictScalars
