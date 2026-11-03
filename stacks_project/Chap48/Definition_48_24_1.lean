/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
import StacksCheckRecall

@[expose] public section

universe u

/- Definition 48.24.1: a scheme is Gorenstein if it is locally Noetherian and every one of its
local rings is Gorenstein. -/
@[stacks 0AWW] #check
  (AlgebraicGeometry.Scheme.Gorenstein : AlgebraicGeometry.Scheme.{u} → Prop)

