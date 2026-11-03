/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Category.PreorderWithAdjoinedIdentities
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.PreorderWithAdjoinedIdentities

open CategoryTheory.Limits

variable {I : Type u} [Preorder I] {C : Type v} [Category.{w} C]

variable [HasEqualizers C]

end CategoryTheory.PreorderWithAdjoinedIdentities
