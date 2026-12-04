/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Intersection
public import ReasLib.AlgebraicGeometry.BivariantClass.Nonnegative.Rational
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Nonnegative rational grading for bivariant intersection

This module pairs the closed-immersion interface for bivariant intersection
with the framework for nonnegative rational bivariant classes. It also
re-exports bilinear algebra and the finite antidiagonals that index pairs
of nonnegative degrees with a fixed sum.
-/

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Nonnegative.Rational

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
variable (i : Z ⟶ X.left) [IsClosedImmersion i]

end AlgebraicGeometry.BivariantClass.Nonnegative.Rational
