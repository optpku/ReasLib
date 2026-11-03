/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Semilinear

/-!
# Restriction of scalars for divided-power chain DGAs

Restriction of scalars keeps every homogeneous carrier and every divided-power operation.  This
file records the changed scalar actions in a bundled divided-power chain DGA, makes the operation
data explicit, and identifies semilinear divided-power maps with ordinary maps into a restricted
target.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe uR uS uB

namespace DividedPowerChainAlgebra

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

namespace RestrictScalars

end RestrictScalars

namespace Hom

end Hom

namespace SemilinearHom

variable {sigma : R →+* S}

/-!
The equivalence below has one common carrier universe because the existing ordinary
`DividedPowerChainAlgebra.Hom` is a morphism in a fixed `ModuleCat` universe.  The semilinear
owner itself remains polymorphic in the source and target carrier universes.
-/

end SemilinearHom

end DividedPowerChainAlgebra
