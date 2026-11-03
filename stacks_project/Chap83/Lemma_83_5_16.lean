/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.SetTheoretic
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 83.5.16 (1): a pre-equivalence relation is a set-theoretic
pre-equivalence relation. -/

/- Lemma 83.5.16 (2): an equivalence relation is a set-theoretic equivalence relation. -/

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
variable (G : GroupoidAlgebraicSpace B)
variable (H : GroupAlgebraicSpace B) (X : GroupAlgebraicSpace.Action H)

-- The pre-relation underlying a groupoid is a set-theoretic pre-equivalence relation.

-- The same conclusion holds for the canonical groupoid of a group action.

