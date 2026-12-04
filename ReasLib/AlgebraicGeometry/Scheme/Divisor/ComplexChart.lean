/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.DeterminantalIdeal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine

/-!
# Imports for complexes on divisor charts

This module re-exports the determinantal ideals of Berthelot–Ogus eta presentations and the
derived section functors for open subsets of ringed spaces. It also exposes the affine-local
nonzerodivisor generator condition for ideal sheaves of effective Cartier divisors.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry nonZeroDivisors

universe u

namespace AlgebraicGeometry.Scheme

namespace DivisorComplexChart

end DivisorComplexChart

end AlgebraicGeometry.Scheme
