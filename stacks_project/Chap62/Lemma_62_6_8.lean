/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.ClosedSubscheme.Flat

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 62.6.8: in the situation of Example 62.5.4, if `S` is locally Noetherian
and `Z` is flat over `S` in dimensions `≥ r`, then the associated fibrewise
family `closedSubschemeFiberCycleFamily f Z r hZ` is a relative `r`-cycle on
`X / S`. -/

