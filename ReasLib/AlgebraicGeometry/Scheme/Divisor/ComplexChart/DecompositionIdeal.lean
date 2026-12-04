/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Decomposition
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart

/-!
# Decomposition ideals for divisor complex charts

This module re-exports the affine complex chart interface for effective Cartier divisors
and the decomposition ideal interface for integer-indexed Berthelot–Ogus eta complexes.
The latter uses splitting loci in individual degrees of a finite free complex and
combines the degree ideals by taking their supremum.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DivisorComplexChart

end AlgebraicGeometry.Scheme.DivisorComplexChart
