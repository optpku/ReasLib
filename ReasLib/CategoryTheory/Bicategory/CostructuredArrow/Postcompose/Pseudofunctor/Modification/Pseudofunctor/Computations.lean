/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Modification.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Computations for target-hom postcomposition

This module exposes both the raw `LocallyDiscrete` fields and the base-facing
`mapIdOp`/`mapCompOp` formulas of `postcompose.pseudofunctor`. The latter hide
the opposite-category bookkeeping, so applications can work directly with
target `1`- and `2`-morphisms.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : Pseudofunctor A C}
variable {X Y : C}

namespace postcompose.pseudofunctor

/-! Base-facing computation formulas for the opposite locally discrete domain. -/

namespace base

/-! Component and source-cell formulas for the base-facing comparisons. -/

end base

end postcompose.pseudofunctor

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
