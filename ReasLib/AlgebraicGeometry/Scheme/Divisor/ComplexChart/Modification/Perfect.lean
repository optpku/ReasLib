/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta.Derived.Perfect
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for perfect complexes on modified divisor charts

This module brings together the blowup and ideal-sheaf imports for divisor-chart
modifications with perfect derived modules on ringed spaces and the derived eta
functor for ideal sheaves on schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.IdealSheaf

universe u

namespace AlgebraicGeometry.Scheme.IsGoodTripleModification

end AlgebraicGeometry.Scheme.IsGoodTripleModification
