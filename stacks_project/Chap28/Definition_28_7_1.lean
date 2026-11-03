/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal
import StacksCheckRecall

@[expose] public section

universe u

/-!
Compatibility entry for Definition 28.7.1. The reusable owner is
`ReasLib.AlgebraicGeometry.Scheme.Normal`.
-/

/- Definition 28.7.1: a scheme is normal when its local rings are normal domains. -/
@[stacks 033I]
#check (AlgebraicGeometry.Scheme.isNormal : AlgebraicGeometry.Scheme.{u} → Prop)

#check (AlgebraicGeometry.Scheme.isNormalAt :
  ∀ X : AlgebraicGeometry.Scheme.{u}, X → Prop)

