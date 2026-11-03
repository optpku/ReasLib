/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteTypePoints
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe

/-!
# Characterizations of finite-type points of algebraic stacks

A point of an algebraic stack is of finite type if and only if it is the image
of a locally-of-finite-type morphism from a singleton algebraic stack, and if
and only if the residual gerbe at that point exists with
locally-of-finite-type inclusion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S}  

namespace existsSingletonLocallyOfFiniteType

end existsSingletonLocallyOfFiniteType

namespace existsResidualGerbeLocallyOfFiniteType

end existsResidualGerbeLocallyOfFiniteType

end AlgebraicGeometry.AlgebraicStack
