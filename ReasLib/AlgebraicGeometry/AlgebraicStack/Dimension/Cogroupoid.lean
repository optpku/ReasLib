/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Deformation.Cogroupoid
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.LocalRingAtPoint
import Mathlib.Tactic.CrossRefAttribute

/-! # Local-ring dimension from a versal cogroupoid presentation -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

open AlgebraicGeometry.GroupoidsOver.Predeformation
open FiberedCategoryOver.Groupoids
open CompleteLocalAlgCat
open GroupoidInFunctors
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
