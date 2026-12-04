/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton.Evaluation
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion.Rational
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Imports for the Chow cohomology Chern character

This module re-exports the Newton polynomial evaluation module and
the rational completion of nonnegative Chow cohomology, together
with tensor products of modules. In the completed grading, the
degree-`n` product is the sum over pairs of degrees adding to `n`.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Theory

end AlgebraicGeometry.ChernClass.Theory
