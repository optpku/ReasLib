/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.Blowup

@[expose] public section

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace

universe u v w

/- Lemma 45.14.15: Assume given data (D0), (D1), and (D2') satisfying axioms
(A1)–(A8). If `b : X' ⟶ X` is the blowup of a nonempty equidimensional smooth
projective scheme `X` of dimension `d` in a smooth nowhere dense center, then
/- 抽象层对角类 mixin：待 RL-2194 完成锚定后移除。 -/
cohomological pushforward along `b` sends `1` to `1`. -/

