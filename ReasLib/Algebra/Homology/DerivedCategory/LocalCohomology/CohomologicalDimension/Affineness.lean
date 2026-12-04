/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.HartshorneLichtenbaum
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Basic

/-!
# Local-cohomological dimension and ideal complements

This module re-exports local-cohomological dimension and the commutative
algebra brought together by the Hartshorne–Lichtenbaum module, including
dimension of completions and top-dimensional minimal primes. It also
provides sections of module sheaves on `Spec A ∖ V(I)` and the section maps
used in comparisons with powers of `I`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A]

end Ideal.LocalCohomology
