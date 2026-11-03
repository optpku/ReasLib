/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.CycleClassPushforward

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

/- Lemma 45.14.16: Assume given data (D0), (D1), and (D2') satisfying axioms
/- 抽象层对角类 mixin：待 RL-2194 完成锚定后移除。 -/
(A1)–(A8). Then the cycle class map γ commutes with pushforward. -/

