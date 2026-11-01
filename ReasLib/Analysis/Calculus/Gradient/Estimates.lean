/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
-/
module

public import ReasLib.Analysis.Calculus.FDeriv.Estimates
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Closed-ball remainder estimates for gradients -/
public section
noncomputable section

/-- A gradient is characterized by a closed-ball estimate for its inner-product remainder. -/
theorem hasGradientAt_iff_forall_norm_sub_le
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {f : E → 𝕜} {f' x : E} :
    HasGradientAt f f' x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : E,
      ‖x - y‖ ≤ δ → ‖f y - f x - inner 𝕜 f' (y - x)‖ ≤ ε * ‖x - y‖ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_iff_forall_norm_sub_le
