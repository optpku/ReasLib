/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Continuity of gradients -/
public section
noncomputable section
open InnerProductSpace

/-- A nonzero order of continuous differentiability gives a continuous gradient at the point. -/
theorem ContDiffAt.continuousAt_gradient
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {n : WithTop ℕ∞} {f : E → 𝕜} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (hn : n ≠ 0) : ContinuousAt (gradient f) x := by
  simpa only [gradient, Function.comp_def] using!
    (toDual 𝕜 E).symm.continuous.continuousAt.comp (hf.continuousAt_fderiv hn)

namespace ReasLib

open Filter

/-- For a function that is twice continuously differentiable on an open domain, the gradient
norms along a subsequence converging to a point of the domain with nonzero gradient have a
positive lower bound on a tail. -/
theorem subseq_gradient_norm_eventually_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {D : Set E} {x : ℕ → E}
    (hD_open : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D) {xStar : E} {φ : ℕ → ℕ}
    (hxStar_mem : xStar ∈ D) (hTendsto : Tendsto (x ∘ φ) atTop (nhds xStar))
    (hGradient_ne : gradient f xStar ≠ 0) :
    ∃ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ε ≤ ‖gradient f (x (φ n))‖ := by
  have hGradCont : ContinuousAt (gradient f) xStar :=
    (hC2.contDiffAt (hD_open.mem_nhds hxStar_mem)).continuousAt_gradient (by decide)
  have hNormTendsto :
      Tendsto (fun n ↦ ‖gradient f (x (φ n))‖) atTop (nhds ‖gradient f xStar‖) :=
    (hGradCont.tendsto.comp hTendsto).norm
  have hpos := norm_pos_iff.mpr hGradient_ne
  have hevent : ∀ᶠ n in atTop, ‖gradient f xStar‖ / 2 < ‖gradient f (x (φ n))‖ :=
    tendsto_const_nhds.eventually_lt hNormTendsto (half_lt_self hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  exact ⟨_, half_pos hpos, N, fun n hn ↦ (hN n hn).le⟩

end ReasLib
