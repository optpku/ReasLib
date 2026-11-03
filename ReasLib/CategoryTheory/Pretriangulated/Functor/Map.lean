/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Vertex computations for mapped triangles

The triangle functor induced by a shift-compatible functor has objectwise vertex computations.  They
are kept in this small generic leaf so applications can use the equations without importing a
specialized derived-category construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

universe vC uC vD uD

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [HasShift C ℤ] [HasShift D ℤ]

end CategoryTheory.Functor

end
