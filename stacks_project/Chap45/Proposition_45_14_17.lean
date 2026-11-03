/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.ToSchemeClassical

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w x y z

/- Proposition 45.14.17: Assume given data (D0), (D1), and (D2') satisfying
/- 抽象层对角类 mixin：待 RL-2194 完成锚定后移除。 -/
axioms (A1)–(A8). Then we have a Weil cohomology theory. -/

