/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Logic.Small.Defs
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap66.Lemma_66_4_6_Topology
public import stacks_project.Chap67.Definition_67_45_2_Integral
public import stacks_project.Chap67.Remark_67_12_5_Opens

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Opens

/-! # Points-open presentation of the finite-part presheaf -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite
universe u

