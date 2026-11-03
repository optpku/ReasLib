/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered colimits and right lifting properties

A right lifting property is stable under a colimit when each testing arrow is compact for that
particular arrow diagram.  The fixed-diagram theorem is the primitive interface; shape-wide and
filtered-colimit theorems package the same condition at successively more uniform levels.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe w w' v u

namespace CategoryTheory.MorphismProperty.rlp

variable {C : Type u} [Category.{v} C]

end CategoryTheory.MorphismProperty.rlp
