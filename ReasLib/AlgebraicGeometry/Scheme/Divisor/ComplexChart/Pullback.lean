/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect

/-!
# Imports for pulling back complexes on divisor charts

This module re-exports the divisor-chart imports together with pullback for effective
Cartier divisors and the theory of perfect complexes. It also exposes affine derived
pullback for complexes with quasicoherent cohomology, which corresponds to derived
extension of scalars on the coordinate rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry nonZeroDivisors

universe u

namespace AlgebraicGeometry.Scheme.DivisorComplexChart

end AlgebraicGeometry.Scheme.DivisorComplexChart

namespace AlgebraicGeometry.Scheme.IsGoodTriple

end AlgebraicGeometry.Scheme.IsGoodTriple
