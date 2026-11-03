/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.ModuleRule
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.SmallSections
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.HigherDirectImage.Restriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry.GroupoidsOver AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 103.5.1: étale higher direct images along quasi-compact quasi-separated
morphisms preserve weak Serre rules satisfying smooth descent and affine
higher-direct-image stability. -/

