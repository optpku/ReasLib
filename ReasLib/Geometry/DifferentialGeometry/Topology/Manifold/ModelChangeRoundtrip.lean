/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.ModelWithCorners
import Mathlib.Geometry.Manifold.Diffeomorph

open scoped ContDiff

namespace ContinuousLinearEquiv

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}

theorem isManifold_transContinuousLinearEquiv_iff (e : E ≃L[𝕜] F) :
    IsManifold (I.transContinuousLinearEquiv e) n M ↔ IsManifold I n M := by
  constructor
  · intro h
    let _ := h
    have hback : IsManifold
        ((I.transContinuousLinearEquiv e).transContinuousLinearEquiv e.symm) n M :=
      inferInstance
    simpa only [ModelWithCorners.transContinuousLinearEquiv_symm] using hback
  · intro h
    let _ := h
    infer_instance

end ContinuousLinearEquiv
