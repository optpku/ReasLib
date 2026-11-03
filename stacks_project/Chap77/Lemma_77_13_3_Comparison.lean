/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category
public import stacks_project.Chap67.Lemma_67_24_2_FieldPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.FormalCompletion.Comparison

/-! # Formal-completion global-sections comparison interface -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.DerivedCategory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived.FormalCompletion.System

universe u

