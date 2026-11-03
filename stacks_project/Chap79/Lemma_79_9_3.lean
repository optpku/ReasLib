/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OnField.Multiplication
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group.Multiplication
import StacksCheckRecall

/-!
# Composition and group law over a field

In Situation 79.9.2 the composition of a groupoid in algebraic spaces on a field
is flat and universally open. In Situation 79.9.1 the group law of a group
algebraic space over a field is flat and universally open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.MonObj

noncomputable section

universe u

/- Lemma 79.9.3: composition of a groupoid on a field and the group law of a
group algebraic space over a field are flat and universally open. -/

