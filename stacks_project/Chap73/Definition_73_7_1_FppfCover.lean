/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap67.Lemma_67_28_11_LocallyOfFinitePresentation
public import stacks_project.Chap67.Lemma_67_30_5_Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf

/-!
# Fppf coverings of algebraic spaces

An fppf covering of an algebraic space is a family of morphisms that are each
flat and locally of finite presentation, and jointly surjective on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u v

