/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.Slicing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.AtPoint
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic

/-!
# Slicing smooth morphisms

This file constructs smooth relative effective Cartier divisors by extending a germ whose
relative differential is nonzero at a smooth point.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
