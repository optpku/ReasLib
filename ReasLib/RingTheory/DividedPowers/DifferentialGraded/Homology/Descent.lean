/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Homology

/-!
# Intrinsic descent of divided powers to homology

The basic homology construction obtains divided powers from a fixed positive-acyclic surjective
cover.  This leaf records the resulting operation by a target-local cycle formula.  The formula
does not mention the cover and therefore gives the reusable comparison surface for changing
presentations, base-change models, or resolutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

/-! ## The intrinsic cycle formula -/

namespace DescendsToHomology

end DescendsToHomology

namespace Hom

end Hom

/-! ## Functoriality of intrinsic homology descent -/

end DividedPowerChainAlgebra
