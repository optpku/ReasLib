/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.CycleGroup.Localization
import stacks_project.Chap42.Situation_42_7_1

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 42.14.2: for an open subscheme `U ⊆ X` and its reduced closed complement,
the sequence of relative degree-`k` cycle groups given by closed pushforward and open pullback
is exact and ends surjectively at the cycle group of `U`. -/

