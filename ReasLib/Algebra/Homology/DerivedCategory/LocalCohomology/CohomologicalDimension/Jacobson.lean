/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Jacobson.Radical
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.NoetherianRestriction
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.KrullDimension

/-!
# Local cohomological dimension and the Jacobson radical

This module reexports the Jacobson radical and the interfaces for local cohomological
dimension and Krull dimension. It also exposes the primewise vanishing predicate for
local cohomology of a localized module with support in the maximal ideal of the local ring.
-/

@[expose] public section

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
