/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smoothness from a uniform second derivative bound

A twice continuously differentiable real-valued function on a real normed
space is globally `L`-smooth exactly when the operator norm of its second
Fréchet derivative is bounded by `L` everywhere. The forward implication
uses the derivative bound for Lipschitz maps, and the reverse applies the
mean value inequality to the first derivative field.
-/

@[expose] public section

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fréchet derivative field of a twice continuously differentiable real-valued function
is differentiable everywhere. -/
lemma differentiableFderivOfContDiffTwo {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) := by
  -- Differentiate once less to make the derivative field itself `C¹`.
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ f) := by
    simpa using hf.fderiv_right (m := 1) (by norm_num)
  -- A `C¹` map is differentiable everywhere.
  exact hfderiv.differentiable_one

/-- A uniform bound by `L` on the Fréchet Hessian operator norm of a twice continuously
differentiable real-valued function makes its derivative field `L`-Lipschitz on the whole space. -/
lemma lipschitzOnWithFderivOfHessianBound {f : E → ℝ} {L : NNReal} (hf : ContDiff ℝ 2 f)
    (hH : ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (L : ℝ)) :
    LipschitzOnWith L (fderiv ℝ f) Set.univ := by
  -- Apply the mean value theorem to the derivative field itself.
  refine
    convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f) ?_ ?_
  · intro x hx
    exact differentiableFderivOfContDiffTwo hf x
  · intro x hx
    -- Convert the real operator-norm bound into the `NNReal`-valued bound expected by mathlib.
    exact NNReal.coe_le_coe.mp (by simpa using hH x)

/-- Global `L`-smoothness bounds the operator norm of the Fréchet Hessian by `L` at every point. -/
lemma hessianOperatorNormLeOfIsLSmooth {f : E → ℝ} {L : NNReal}
    (hs : is_l_smooth_on f Set.univ L) :
    ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (L : ℝ) := by
  -- Unpack smoothness to expose the global Lipschitz control of the derivative field.
  rw [is_l_smooth_on] at hs
  intro x
  -- The converse mean value inequality turns the Lipschitz estimate back into a derivative bound.
  simpa using
    norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) (f := fderiv ℝ f) (x₀ := x) (s := Set.univ)
      (by simp) hs.2

/-- A twice continuously differentiable real-valued function on a real normed space is
globally `L`-smooth if and only if the operator norm of its Fréchet Hessian is at most `L`
at every point. -/
theorem is_l_smooth_iff_hessian_operator_norm_le
    {f : E → ℝ} {L : NNReal} (hf : ContDiff ℝ 2 f) :
    is_l_smooth_on f Set.univ L ↔
      ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (L : ℝ) := by
  constructor
  · intro hs
    -- The reverse mean value inequality extracts the Hessian bound from derivative Lipschitzness.
    exact hessianOperatorNormLeOfIsLSmooth hs
  · intro hH
    rw [is_l_smooth_on]
    refine ⟨?_, lipschitzOnWithFderivOfHessianBound hf hH⟩
    -- A `C²` function is differentiable everywhere, which supplies the first field.
    have hcont : ContDiff ℝ 1 f := by
      simpa using hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
    have hdiff : Differentiable ℝ f := hcont.differentiable_one
    intro x hx
    exact hdiff x

/-- A twice continuously differentiable real-valued function on a real normed space is
globally `L`-smooth if and only if the nonnegative operator norm of its Fréchet Hessian is
at most `L` at every point. -/
theorem is_l_smooth_iff_hessian_operator_nnnorm_le
    {f : E → ℝ} {L : NNReal} (hf : ContDiff ℝ 2 f) :
    is_l_smooth_on f Set.univ L ↔
      ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖₊ ≤ L := by
  rw [is_l_smooth_iff_hessian_operator_norm_le hf]
  constructor
  · intro h x
    exact NNReal.coe_le_coe.mp (by simpa using h x)
  · intro h x
    simpa using NNReal.coe_le_coe.mpr (h x)

end
