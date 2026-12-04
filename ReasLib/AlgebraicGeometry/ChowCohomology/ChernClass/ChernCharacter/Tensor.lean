/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ChernCharacter
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton.Tensor
public import ReasLib.AlgebraicGeometry.ChowCohomology.Rational

/-!
# Imports for the Chow Chern character of tensor products

This module re-exports the Chow cohomology Chern character module,
the Newton polynomial module for tensor products of finite locally
free bundles, and the rational Chow cohomology module.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Theory

end AlgebraicGeometry.ChernClass.Theory
