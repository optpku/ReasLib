/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Inner-product asymptotics

Continuity at a point makes the inner product of the image displacement and the
base-point displacement negligible to first order.
-/

public section

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `G` is continuous at `y`, then the inner product of `G z - G y` with
`z - y` is little-o of `z - y` as `z` tends to `y`. -/
lemma isLittleO_inner_sub_of_continuousAt (G : E → E) (y : E)
    (hG : ContinuousAt G y) :
    (fun z ↦ inner ℝ (G z - G y) (z - y)) =o[𝓝 y] fun z ↦ z - y := by
  have hsmall : (fun z ↦ ‖G z - G y‖) =o[𝓝 y] (fun _ : E ↦ (1 : ℝ)) := by
    apply Asymptotics.IsLittleO.norm_left
    exact (Asymptotics.isLittleO_one_iff ℝ).2
      (tendsto_sub_nhds_zero_iff.2 hG)
  have hproduct :
      (fun z ↦ ‖G z - G y‖ * ‖z - y‖) =o[𝓝 y] fun z ↦ z - y := by
    simpa only [one_mul, Asymptotics.isLittleO_norm_right] using
      hsmall.mul_isBigO (Asymptotics.isBigO_refl (fun z : E ↦ ‖z - y‖) (𝓝 y))
  exact (Asymptotics.IsBigO.of_norm_le fun z ↦
    norm_inner_le_norm (𝕜 := ℝ) (G z - G y) (z - y)).trans_isLittleO hproduct
