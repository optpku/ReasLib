/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalSystem
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.Algebra.Category.CommRingCat.InverseSystem
public import stacks_project.Chap65.Definition_65_12_1_Subspace
public import stacks_project.Chap65.Lemma_65_6_2_OfOver
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap66.Lemma_66_29_2_Pullback
public import stacks_project.Chap67.Definition_67_4_2_Separation
public import stacks_project.Chap67.Lemma_67_24_2_FieldPoints
public import stacks_project.Chap67.Lemma_67_28_8_FinitePresentation
public import stacks_project.Chap76.«76_42_5_1_ProperSupport»
public import stacks_project.Chap77.Theorem_77_4_7_FlatOver

/-!
# Proper flat formal systems of modules on algebraic spaces

Typed compatibility checks for the canonical formal-system constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

#check (stageSpec : ∀ {A : SequentialInverseSystem CommRingCat.{u}} (A_lim : LimitCone A) (n : ℕ),
    AlgebraicSpace (Spec A_lim.cone.pt))

#check (stageSpecToBase : ∀ {A : SequentialInverseSystem CommRingCat.{u}} (A_lim : LimitCone A) (n : ℕ),
    stageSpec A_lim n ⟶ ofOver (Over.mk (𝟙 (Spec A_lim.cone.pt))))

end AlgebraicGeometry.AlgebraicSpace.Modules
