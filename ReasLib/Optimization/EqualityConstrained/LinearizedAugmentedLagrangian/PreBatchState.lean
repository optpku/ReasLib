/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The state before sampling a new batch

The canonical run and the localized transition use the same four coordinates.
The localized run adds its invariant on this state.
-/

namespace LALM

variable {n m : ℕ}

/-- A pre-batch state records the current and previous
points, the current multiplier, and the preceding raw estimate. -/
public abbrev PreBatchState :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)

end LALM
