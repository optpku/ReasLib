/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit

/-!
# Base change of integral and finite morphisms of algebraic stacks

Integral and finite morphisms of algebraic stacks are stable under base change,
both for arbitrary bilimit cones and for the canonical 2-fibre-product projections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsIntegralHom

end AlgebraicGeometry.AlgebraicStack.IsIntegralHom

namespace AlgebraicGeometry.AlgebraicStack.IsFinite

end AlgebraicGeometry.AlgebraicStack.IsFinite
