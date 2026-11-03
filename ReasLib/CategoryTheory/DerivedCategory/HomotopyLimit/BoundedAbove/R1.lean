/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.BoundedAbove
public import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sharp Upper Bounds from Vanishing of `R¹lim`

The only possible extra top cohomology of a uniformly bounded sequential homotopy limit is the
first derived inverse limit of the top cohomology tower.  Vanishing of that object recovers the
original upper bound.
@stack 09AU
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe w v u

namespace CategoryTheory.HomotopyLimit.IsOf

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
variable [HasLimitsOfShape ℕᵒᵖ C]
variable {Ksys : SequentialInverseSystem (DerivedCategory C)}
variable {K : DerivedCategory C}

end CategoryTheory.HomotopyLimit.IsOf
