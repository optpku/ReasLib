/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Norm.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree

/-!
# Norms and function-field degrees

This module re-exports the algebra norm, given by the determinant of left
multiplication, and the function-field degree of a morphism of integral schemes.
For a supplied finite extension of function fields, the degree is its dimension
over the base function field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
