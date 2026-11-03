/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.VersalRing
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FormalBranches
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint.Induced
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint.Restriction
public import ReasLib.AlgebraicGeometry.CompleteLocalAlgebra.ResidueExtension
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Completion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.AlgebraicStack
public import ReasLib.AlgebraicGeometry.GroupoidsOver.SmoothFiniteTypeObject
public import ReasLib.RingTheory.Regular.GRing
public import ReasLib.RingTheory.Smooth.Adic.Basic

/-! # Effective realizations and compatible comparisons of versal rings -/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open FiberedCategoryOver.Groupoids
open GroupoidsOver
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} [IsLocallyNoetherian S] {X : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack

