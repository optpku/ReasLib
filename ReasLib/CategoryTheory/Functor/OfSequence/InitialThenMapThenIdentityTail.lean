/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.OfSequence.InitialThenMapThenIdentityTail.Basic
public import ReasLib.CategoryTheory.Functor.OfSequence.InitialThenMapThenIdentityTail.Map

/-!
# Stabilizing sequential diagrams of a morphism

The public imports construct the sequence `⊥ ⟶ X ⟶ Y ⟶ Y ⟶ ⋯` associated to a
morphism `X ⟶ Y` in a category with an initial object and identify its colimit with
the stable stage `Y`. They also provide the stagewise maps induced by a commutative
square between two such morphisms.
-/
