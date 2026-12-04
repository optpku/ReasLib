/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta.Derived.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Blowup

/-!
# Base change for modifications of divisor complex charts

This module re-exports the perfect-complex and derived eta pullback interfaces for
modifications of divisor complex charts. It also exports the interface relating strict
transforms to blowups in the inverse-image center, including the module comparison.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.IdealSheaf

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTripleModification

end AlgebraicGeometry.Scheme.IsGoodTripleModification
