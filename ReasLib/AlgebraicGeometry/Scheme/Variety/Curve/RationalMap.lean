/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-!
# Rational maps and normal curves

This module re-exports rational maps of schemes and normality, expressed as
normality of the local ring at each point. It also brings together the imports
for valuative extension on curves, including function fields and discrete
valuation rings.
-/

public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
