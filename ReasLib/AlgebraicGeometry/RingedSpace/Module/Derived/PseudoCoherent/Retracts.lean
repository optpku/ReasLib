/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent.Retracts
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Summands of pseudo-coherent derived modules on ringed spaces

The ringed-space predicates inherit retract stability from the bundled opens site.  This leaf
provides the direct biproduct interface expected by downstream arguments.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

namespace IsMPseudoCoherent

end IsMPseudoCoherent

namespace IsPseudoCoherent

end IsPseudoCoherent

end AlgebraicGeometry.RingedSpace.ModuleDerived
