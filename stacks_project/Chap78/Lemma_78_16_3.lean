/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.StabilizerAction
import StacksCheckRecall

universe u

open CategoryTheory AlgebraicGeometry

/- Lemma 78.16.3: the stabilizer group algebraic space of a groupoid in algebraic
spaces acts canonically on the arrow space over the target, with action induced by
groupoid composition. -/

