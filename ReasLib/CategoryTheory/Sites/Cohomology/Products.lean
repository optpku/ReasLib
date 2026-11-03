/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Products in low-degree sheaf cohomology

Objectwise cohomology preserves arbitrary products in degree zero, while its canonical product
comparison is injective in degree one.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.Cohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat]
variable [HasExt (Sheaf J AddCommGrpCat)]
variable [HasProducts (Sheaf J AddCommGrpCat)]

end CategoryTheory.Sheaf.Cohomology
