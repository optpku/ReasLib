/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.StrongSplitting
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme

/- Situation 79.15.2 (Strong splitting): standing hypotheses for a pointed groupoid scheme. -/
@[stacks 04RL] #check (AlgebraicGeometry.GroupoidScheme.StrongSplitting :
  ∀ {S : Scheme.{u}} (G : GroupoidScheme S) (point : G.U.left), Prop)

end AlgebraicGeometry.GroupoidScheme
