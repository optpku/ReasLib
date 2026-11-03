/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Kan extensions from adjunctions

A left adjoint functor automatically has pointwise right Kan extensions,
and a right adjoint functor automatically has pointwise left Kan extensions.
These are global instances so that `sheafPushforwardCocontinuous` and related
constructions elaborate without manual `letI` plumbing.
-/

@[expose] public section

open CategoryTheory Limits

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory

namespace Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

end Functor

end CategoryTheory
