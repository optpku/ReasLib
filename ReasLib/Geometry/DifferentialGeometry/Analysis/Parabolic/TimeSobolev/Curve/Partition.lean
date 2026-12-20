/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

def partitionIntervalLength {m : ℕ} (t : Fin (m + 1) → Real) (i : Fin m) : Real :=
  t i.succ - t i.castSucc

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
