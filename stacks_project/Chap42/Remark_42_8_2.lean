/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.CycleGroup.Pointwise
public import stacks_project.Chap42.Situation_42_7_1
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.CycleGroup

universe u

variable {S X : Scheme.{u}} (f : X ⟶ S)
variable [UniversallyCatenary S] [LocallyOfFiniteType f]
variable (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

/- Remark 42.8.2: under Situation 42.7.1, the group of `k`-cycles is the subgroup
of locally finite degree-zero Milnor K-coefficient families at points of relative
dimension `k`. The ambient dependent product permits infinite global support, as
required by the primed-sum convention: only the nonzero coefficients in each
quasi-compact open are required to form a finite set. -/

/- The identification sends each integer cycle coefficient through `degreeZeroMap`. -/

#check ((Pointwise.locallyFinite (f.relativeDimensionFunction δ) k).subtype :
  Pointwise.locallyFinite (f.relativeDimensionFunction δ) k →+
    Pointwise.Coefficients (f.relativeDimensionFunction δ) k)
