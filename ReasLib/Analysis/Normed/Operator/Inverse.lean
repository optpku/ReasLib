/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local bounds for inverses of continuous linear maps

Near an invertible continuous linear map `A` with complete domain, the operator
norms of the formal inverses are uniformly bounded. Continuity of inversion at
`A` gives a neighborhood on which `‖A.inverse‖ + 1` is a bound.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 5, for the application to a reference Jacobian.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E]

/-- Near an invertible continuous linear map `A`, the operator norms of the formal inverses
are uniformly bounded. -/
theorem ContinuousLinearMap.IsInvertible.exists_norm_inverse_le
    {A : E →L[𝕜] F} (hA : A.IsInvertible) :
    ∃ ρ > 0, ∃ ξ > 0, ∀ ⦃B : E →L[𝕜] F⦄, ‖B - A‖ < ρ → ‖B.inverse‖ ≤ ξ := by
  have hInverse :
      ContinuousAt (fun B : E →L[𝕜] F ↦ B.inverse) A := by
    exact (hA.contDiffAt_map_inverse (𝕜 := 𝕜) (n := 1)).continuousAt
  have hNear :
      {B : E →L[𝕜] F | ‖B.inverse - A.inverse‖ < 1} ∈ nhds A := by
    simpa [Set.preimage, Metric.mem_ball, dist_eq_norm] using
      hInverse (Metric.ball_mem_nhds A.inverse zero_lt_one)
  rcases Metric.mem_nhds_iff.mp hNear with ⟨ρ, hρ, hρsub⟩
  refine ⟨ρ, hρ, ‖A.inverse‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, ?_⟩
  intro B hB
  have hBball : B ∈ Metric.ball A ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hB
  have hclose : ‖B.inverse - A.inverse‖ < 1 := hρsub hBball
  have htriangle :
      ‖B.inverse‖ ≤ ‖B.inverse - A.inverse‖ + ‖A.inverse‖ := by
    calc
      ‖B.inverse‖ = ‖(B.inverse - A.inverse) + A.inverse‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖B.inverse - A.inverse‖ + ‖A.inverse‖ := norm_add_le _ _
  simpa only [add_comm (1 : ℝ) ‖A.inverse‖] using
    htriangle.trans (add_le_add_left hclose.le ‖A.inverse‖)
