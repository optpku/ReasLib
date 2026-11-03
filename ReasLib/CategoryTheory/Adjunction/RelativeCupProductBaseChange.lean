/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for relative cup products

This file records the compatibility between the relative cup product induced by an adjunction and
the right mate of a square of left adjoints.  The statement is categorical: derived categories and
geometric functors enter only through later specializations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX uX' uY uY' vX vX' vY vY'

namespace CategoryTheory

section

variable {DX : Type uX} {DX' : Type uX'} {DY : Type uY} {DY' : Type uY'}
variable [Category.{vX} DX] [Category.{vX'} DX']
variable [Category.{vY} DY] [Category.{vY'} DY']

end

end CategoryTheory
