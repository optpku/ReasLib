/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Theory
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.RankDecomposition
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Imports for polynomials in Chern classes

This module combines Chern class theory and the rank decomposition interface
with weighted homogeneous multivariate polynomials. Weighted degree is the
grading used for polynomials in Chern classes, with the variable for the
`i`th class assigned weight `i`.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernPolynomial

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

end AlgebraicGeometry.ChernPolynomial
