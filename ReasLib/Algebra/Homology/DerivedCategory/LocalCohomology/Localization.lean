/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Local cohomology and localization at a prime

This module re-exports localization of a commutative ring at a prime,
which inverts the elements outside that prime. It also exposes the bounds
on degrees of local cohomology of the ring used to define the
cohomological dimension of a finitely generated ideal.
-/

@[expose] public section

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
