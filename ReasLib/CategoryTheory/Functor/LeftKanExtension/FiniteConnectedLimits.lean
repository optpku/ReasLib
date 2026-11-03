/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.IsConnected
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Types.Multiequalizer

/-!
# Finite connected limits of left Kan extensions

This leaf owns the topology-independent finite-connected-limit criterion for
left Kan extension of `Type`-valued presheaves.
-/

@[expose] public section

open CategoryTheory Limits

universe w t v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.LeftKanExtension

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (u : C ⥤ D)
variable [∀ P : Cᵒᵖ ⥤ Type t, u.op.HasPointwiseLeftKanExtension P]

namespace Pullbacks

end Pullbacks

end CategoryTheory.Functor.LeftKanExtension
