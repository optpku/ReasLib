/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.Difference
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.SmoothCurve
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.SumRank
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum.Factorization

/-!
# Complements of relative effective Cartier divisors

This module re-exports the factorization of an inclusion of effective Cartier
divisors as a divisor sum and the relative effectivity of the complementary
divisor. It also exports results relating relative effective Cartier divisors
on smooth relative curves to finite locally free closed subschemes and
computing the rank of their sum.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

end AlgebraicGeometry.Scheme.IdealSheafData
