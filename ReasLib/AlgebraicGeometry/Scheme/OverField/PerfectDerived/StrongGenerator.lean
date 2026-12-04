/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.PerfectDerived
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Strong generators for perfect derived categories

This module combines Mathlib's triangulated generator API with perfect
derived categories over a field and the APIs for smooth and proper
morphisms. A strong generator yields every object using a uniform bound on
the number of extensions needed, allowing shifts, finite sums, and direct
summands.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.SchemeOverField.PerfectDerived

end AlgebraicGeometry.SchemeOverField.PerfectDerived
