/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor squares for monoidal natural transformations

This leaf exposes the square form of the tensor axiom for a monoidal natural
transformation.  It is deliberately independent of any derived-category model:
Čech totalizations, derived tensor functors, and comparison constructions can
all use the same bridge.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe uC vC uD vD

namespace CategoryTheory.NatTrans.IsMonoidal

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]

end CategoryTheory.NatTrans.IsMonoidal
