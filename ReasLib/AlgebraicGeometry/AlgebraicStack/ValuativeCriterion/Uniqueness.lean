/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeSquare
public import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Uniqueness in the valuative criterion for algebraic stacks

Uniqueness requires exactly one compatible 2-morphism between any two coherent
lifts of a valuative square. It does not require a lift to exist and is stable
under composition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.ValuativeCriterion

namespace Uniqueness

end Uniqueness

end AlgebraicGeometry.AlgebraicStack.ValuativeCriterion
