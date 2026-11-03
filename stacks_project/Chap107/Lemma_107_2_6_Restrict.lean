/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.OpenRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint.Induced

/-!
# Open restriction of 2-Yoneda morphisms and induced residue-field points

Compatibility checks for open restriction and the induced residue-field point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open GroupoidsOver
open AlgebraicGeometry.AlgebraicStack.FieldValuedPoint
open scoped Bicategory

noncomputable section

universe u

