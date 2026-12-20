/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Metric.Packing
import Mathlib.Topology.MetricSpace.Completion

set_option autoImplicit false
open Set

namespace Metric

theorem compactSpace_completion_of_totallyBounded {α : Type*} [UniformSpace α]
    (h : TotallyBounded (univ : Set α)) :
    CompactSpace (UniformSpace.Completion α) := by
  have htb := (h.image (UniformSpace.Completion.uniformContinuous_coe α)).closure
  rw [image_univ, UniformSpace.Completion.denseRange_coe.closure_range] at htb
  exact isCompact_univ_iff.mp
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isComplete_univ⟩)

end Metric
