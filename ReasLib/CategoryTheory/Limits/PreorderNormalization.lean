/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Category.PreorderWithAdjoinedIdentities
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Preorder indexing categories and equalizers

This module re-exports the category associated to a preorder with adjoined identities
and Mathlib's theory of equalizers. An equalizer of two parallel morphisms is universal
among morphisms into their common source on which the two composites agree.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.PreorderWithAdjoinedIdentities

open CategoryTheory.Limits

variable {I : Type u} [Preorder I] {C : Type v} [Category.{w} C]

variable [HasEqualizers C]

end CategoryTheory.PreorderWithAdjoinedIdentities
