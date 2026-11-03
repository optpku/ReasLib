/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResolutionProperty.RelativeAmple
public import stacks_project.Chap75.Definition_75_28_1_ResolutionProperty
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 75.28.2: if `Y` is a quasi-compact quasi-separated algebraic space with the
resolution property and some invertible module on `X` is `f`-ample, then `X` has the
resolution property. -/

