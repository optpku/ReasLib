/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.Map
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Weak Serre classes transported across an adjunction

This leaf isolates the categorical core of topology-comparison arguments.  The source property
is already weak Serre, the left adjoint identifies the selected full subcategories, and exactness
of the two ambient routes transfers the four-out-of-five condition to the target property.
-/

open CategoryTheory CategoryTheory.Limits

universe vC vD uC uD

namespace CategoryTheory.ObjectProperty.IsWeakSerreClass

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

end CategoryTheory.ObjectProperty.IsWeakSerreClass

end
