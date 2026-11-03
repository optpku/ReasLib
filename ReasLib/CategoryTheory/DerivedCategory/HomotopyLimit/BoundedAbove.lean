/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coarse Upper Bounds for Sequential Homotopy Limits

Without a Mittag-Leffler condition, a sequential homotopy limit of objects in `D^{≤ b}` can
acquire cohomology in degree `b + 1`.  This file owns that general, presentation-independent
bound.  Sharper bounds with an explicit `R¹lim` hypothesis live in the `R1` leaf.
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
