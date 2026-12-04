/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.BivariantClass.Additive

/-!
# Imports for rational nonnegative bivariant classes

This module re-exports the bivariant additivity module and Mathlib's basic
tensor product theory for modules. Tensoring over the integers with the
rationals is the scalar extension underlying rational coefficients.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Nonnegative.Rational

variable {S : Scheme.{u}} (δ : S → ℤ) [UniversallyCatenary S] [IsDimensionFunction δ]
variable {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]

namespace Completion

end Completion

end AlgebraicGeometry.BivariantClass.Nonnegative.Rational
