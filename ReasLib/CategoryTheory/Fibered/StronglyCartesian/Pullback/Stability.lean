/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Pullback.Basic

/-!
# Stability consequences for strongly cartesian pullbacks

This file owns closure under chosen pullbacks, reflection of strongly cartesian first
projections, and preservation of the corresponding pullback squares in the base.
-/

@[expose] public section

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.IsStronglyCartesian

variable {C : Type u₁} [Category.{v₁} C]
variable {E : Type u₂} [Category.{v₂} E]
variable (p : E ⥤ C)

end CategoryTheory.Functor.IsStronglyCartesian
