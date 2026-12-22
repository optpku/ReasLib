/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic

/-! # Tracing a two-tensor against an inverse metric -/

namespace DifferentialGeometry.Geometry.Connection

noncomputable def trace2
    {ι : Type*} [Fintype ι]
    (gInv T : ι -> ι -> Real) : Real :=
  ∑ i : ι, ∑ j : ι, gInv i j * T i j

end DifferentialGeometry.Geometry.Connection
