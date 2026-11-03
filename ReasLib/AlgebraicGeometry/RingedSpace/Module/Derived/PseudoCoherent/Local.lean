/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived

@[expose] public section

/-!
# Open-cover criteria for pseudo-coherence

This leaf exposes the top-space open-cover formulations used on ringed spaces.  The predicates
remain owned by the generic ringed-site API; these are the construction and elimination views
needed by local arguments.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace CochainComplex

end CochainComplex

namespace ModuleDerived

end ModuleDerived

end AlgebraicGeometry.RingedSpace
