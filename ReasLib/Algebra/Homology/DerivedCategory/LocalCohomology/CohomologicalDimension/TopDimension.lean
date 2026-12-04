/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealComplement
public import ReasLib.RingTheory.Ideal.MinimalPrime.TopDimension

/-!
# Local cohomology in top dimension

This module reexports the interfaces for local cohomological dimension, Krull dimension,
and local cohomology with support in the zero locus of an ideal. It also exposes the
set of minimal primes whose quotients have the same Krull dimension as the ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DerivedCategory
open CategoryTheory.DerivedCategory.LocalCohomology

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
