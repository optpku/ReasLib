/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.BaseChange.Principal
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta.Derived

/-!
# Pullback of divisor complex charts and derived décalage

This module re-exports the pullback framework for complex charts along effective Cartier divisors
and derived décalage for ideal sheaves on schemes. The latter includes the comparison with
ring-level derived décalage on principal affine schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.IdealSheaf.Eta.Derived

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTriple

end AlgebraicGeometry.Scheme.IsGoodTriple
