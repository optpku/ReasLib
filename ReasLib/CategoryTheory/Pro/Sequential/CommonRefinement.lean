/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.Realization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Common-refinement classes of sequential pro-morphisms

Two monotone representatives define the same pro-morphism exactly when they agree after a common
refinement.  This leaf owns the relation, its quotient, and the canonical comparison with the
actual Hom-set in `Pro C`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Pro.SequentialHom

variable {C : Type u} [Category.{v} C] {X Y : ℕᵒᵖ ⥤ C}

end CategoryTheory.Pro.SequentialHom
