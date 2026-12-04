/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Universal openness and polynomial evaluation

This module re-exports the theory of universally open scheme morphisms, whose
underlying maps are open after arbitrary base change. It also re-exports evaluation
of multivariate polynomials at assigned values, including evaluation along a map
of coefficient semirings.
-/

@[expose] public section

open scoped BigOperators

universe u

namespace AlgebraicGeometry.UniversallyOpen

end AlgebraicGeometry.UniversallyOpen
