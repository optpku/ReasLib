/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt

/-! # Residue-field points induced by objects of groupoid fibrations -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.FieldValuedPoint

open GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack.FieldValuedPoint
