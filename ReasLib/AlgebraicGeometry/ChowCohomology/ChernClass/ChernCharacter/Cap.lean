/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ChernCharacter

/-!
# Chern character imports for cap products

This module re-exports the ingredients for the Chern character in
operational Chow cohomology. Newton polynomial evaluation supplies the
power sums in the Chern classes, and rational completion accommodates the
factorial denominators and the sum over all degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Theory

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom]

end AlgebraicGeometry.ChernClass.Theory
