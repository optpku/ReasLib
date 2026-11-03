/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.LowerResolution.Injective.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.Truncation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower-truncation resolution limits on ringed spaces

This leaf joins the generic injective lower-truncation resolution API to the local
cohomological convergence criteria for modules on a ringed space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Truncation.Resolution

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Truncation.Resolution

end
