/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Limit.ComplexComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of sequential limits of module complexes

This file specializes the ringed-site complex-tower API to the opens of a ringed space.  Its
covering hypothesis is `Opens.IsBasis` itself: an arbitrary topological basis need not be downward
closed, so it is not repackaged as `HasEnoughObjectsWithProperty (· ∈ 𝓑)`.
-/

@[expose] public section

-- Local instance justification (proof-local temporary data): the degreewise and cohomology tower comparisons commute limits through the fixed moduleUnderlyingSheaf functor using its named preservation proof.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Complex

variable {X : RingedSpace.{u}}

namespace Degree

end Degree

namespace Cohomology

end Cohomology

namespace Underlying

end Underlying

namespace Comparison

end Comparison

namespace Projection

end Projection

namespace Comparison

end Comparison

end AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Complex

end
