/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.Cohomology
public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived limits of single-degree towers

This file is the presentation-independent interface for a sequential homotopy limit of objects
concentrated in one degree.  The output uses the canonical Milnor cokernel
`SequentialInverseSystem.Milnor.ProductCone.canonicalR1`; the older
`IsDerivedLimit`/`firstDerivedLimit` spelling is retained in the compatibility leaf.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory.HomotopyLimit.IsOf

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
variable [HasLimitsOfShape ℕᵒᵖ C]

end CategoryTheory.HomotopyLimit.IsOf

end
