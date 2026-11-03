/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite type under restriction of scalars

This file separates the algebraic change-of-rings part of finite generation from any
topological pushforward. Restriction of scalars always reflects finite type; it preserves finite
type when the map of ring sheaves is locally surjective.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R R' : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace IsFiniteType

end IsFiniteType

variable (α : R ⟶ R') [Sheaf.IsLocallySurjective α]
variable (M : SheafOfModules.{w} R') [M.IsFiniteType]

end SheafOfModules
