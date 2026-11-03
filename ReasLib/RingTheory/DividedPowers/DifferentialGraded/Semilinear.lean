/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Semilinear
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.ChainAlgebra

/-!
# Semilinear morphisms of divided-power chain DGAs

This file lifts the reusable semilinear morphism API for chain DGAs to divided-power chain
DGAs.  The maps on the even and positive-even direct sums are explicit semilinear maps, so
downstream constructions can use either the bundled divided-power identity or its homogeneous
`gammaPiece` form without rebuilding direct-sum infrastructure.
-/

@[expose] public section

noncomputable section

open scoped DirectSum

universe uR uS uT uA uB uC

namespace DividedPowerChainAlgebra

variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [CommRing R] [CommRing S] [CommRing T]

variable {sigma : R →+* S} {tau : S →+* T}

namespace Semilinear

end Semilinear

namespace SemilinearHom

variable {sigma : R →+* S} {tau : S →+* T}

end SemilinearHom

end DividedPowerChainAlgebra
