/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GRingStalks
import StacksCheckRecall

/-!
# Extra G-ring hypothesis for Artin contractions
-/

@[expose] public section

universe u

/- Remark 98.27.2: the Artin contraction argument requires the local rings of
the base scheme to be G-rings. The desired result for every Situation 98.27.1
remains unresolved without this assumption. -/
@[stacks 0GH9] #check
  (AlgebraicGeometry.Scheme.HasGRingStalks : AlgebraicGeometry.Scheme.{u} → Prop)

