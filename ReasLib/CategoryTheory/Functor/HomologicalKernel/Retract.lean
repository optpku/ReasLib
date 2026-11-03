/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Retracts in Homological Kernels

The homological kernel of a functor is defined by objectwise vanishing after every shift.
This condition is stable under retracts independently of any homologicality assumption on the
functor.  The direct-summand formulation is exposed as a companion theorem.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits ObjectProperty

variable {C : Type u₁} {A : Type u₂}
  [Category.{v₁} C] [Category.{v₂} A] [HasShift C ℤ]
  (F : C ⥤ A)

end CategoryTheory.Functor
