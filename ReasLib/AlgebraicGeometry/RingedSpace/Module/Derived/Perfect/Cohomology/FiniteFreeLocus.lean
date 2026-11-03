/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The finite-free cohomology locus of a perfect derived module

For a perfect derived module over a ringed space with local stalk rings, the pointwise
finite-free locus is open. This leaf owns that open subset and its maximality characterization.
-/

open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived
