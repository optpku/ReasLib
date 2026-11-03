/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.SymmDiff
public import stacks_project.Chap65.Lemma_65_12_4_Immersion
public import stacks_project.Chap67.Definition_67_4_2_Separation
public import stacks_project.Chap67.Definition_67_45_2_Integral
public import stacks_project.Chap79.Lemma_79_12_2_FinitePart
public import stacks_project.Chap79.Lemma_79_12_4

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Boolean

/-! # Boolean operations on compatible finite-part opens -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace.FinitePart AlgebraicGeometry.AlgebraicSpace.FinitePart.Point
universe u

