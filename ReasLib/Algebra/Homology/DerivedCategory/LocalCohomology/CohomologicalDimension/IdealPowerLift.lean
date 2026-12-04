/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Hom
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

/-!
# Ideal-power Hom systems and local-cohomological dimension

This module re-exports local-cohomological dimension and two direct systems
of module homomorphisms. Their stages are `Hom_R(I^n, M)` and
`Hom_R(I^n, M / M_n)`, where `M_n` is the submodule annihilated by `I^n`.
-/

@[expose] public section

open scoped BigOperators

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end Ideal.LocalCohomology
