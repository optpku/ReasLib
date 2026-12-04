/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckLarge
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.ShrinkYoneda

/-!
# Grothendieck categories of modules and universe changes

This module re-exports the large-site constructions of separators and the
Grothendieck abelian results for presheaves and sheaves of modules. It also
re-exports the transfer of module structures to smaller universes and the
Yoneda and co-Yoneda embeddings with values in a universe in which the category
is locally small.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v r w

namespace PresheafOfModules

section Free

variable {C : Type u} [Category.{v} C] [UnivLE.{max v r, w}]
  (R : Cᵒᵖ ⥤ RingCat.{r})

end Free

section Generator

variable {C : Type u} [Category.{v} C] [UnivLE.{max u v r, w}]
  (R : Cᵒᵖ ⥤ RingCat.{r})

end Generator

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [UnivLE.{max u v r, w}]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J RingCat.{r})

end SheafOfModules
