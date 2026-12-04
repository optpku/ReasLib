/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta.Derived

/-!
# Imports for affine divisor-chart modifications

This module combines the blowup and ideal-sheaf interfaces for divisor-chart modifications
with the derived eta interface for schemes. The latter relates derived eta for a principal
effective Cartier ideal on an affine scheme to derived eta over its coordinate ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CochainComplex.BerthelotOgus.Int
open RingedSpace.IdealSheaf.Eta.Derived
open scoped AlgebraicGeometry nonZeroDivisors

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTripleModification

end AlgebraicGeometry.Scheme.IsGoodTripleModification
