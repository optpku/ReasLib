/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import stacks_project.Chap103.Lemma_103_6_2
public import stacks_project.Chap103.Lemma_103_10_1
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.DirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.HigherDirectImage

/-! # Quasi-coherent direct images along quasi-compact quasi-separated morphisms

Typed compatibility checks for the canonical direct images and their
flat-base-change presentations, retaining prerequisite source exports.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory
universe u

