/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import ReasLib.Analysis.SpecialFunctions.Logarithm
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Concavity and gradients of logarithmic transforms

Taking the logarithm of a concave function that is strictly positive on its domain
preserves concavity. At a point where the original function has a gradient and its
value is nonzero, the transformed gradient is the original gradient divided by
that value.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

public section

universe u

/-- The logarithmic transform of a concave function that is strictly positive on its domain
is concave on the same domain. -/
theorem ConcaveOn.logarithmicTransform
    {E : Type u} [AddCommMonoid E] [Module ℝ E] {s : Set E} {ψ : E → ℝ}
    (hψ : ConcaveOn ℝ s ψ) (hpos : ∀ x ∈ s, 0 < ψ x) :
    ConcaveOn ℝ s (_root_.logarithmicTransform ψ) := by
  refine ⟨hψ.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have havg : a * ψ x + b * ψ y ≤ ψ (a • x + b • y) := by
    simpa only [smul_eq_mul] using hψ.2 hx hy ha hb hab
  have havg_pos : 0 < a * ψ x + b * ψ y := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by simpa [ha0] using hab
      simpa [ha0, hb1] using hpos y hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (hpos x hx))
        (mul_nonneg hb (hpos y hy).le)
  have hcomb_pos : 0 < ψ (a • x + b • y) := hpos _ (hψ.1 hx hy ha hb hab)
  simp only [logarithmicTransform_apply, smul_eq_mul]
  calc
    a * Real.log (ψ x) + b * Real.log (ψ y) ≤ Real.log (a * ψ x + b * ψ y) := by
      simpa only [smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.2
          (show ψ x ∈ Set.Ioi (0 : ℝ) from hpos x hx)
          (show ψ y ∈ Set.Ioi (0 : ℝ) from hpos y hy) ha hb hab
    _ ≤ Real.log (ψ (a • x + b • y)) :=
      Real.strictMonoOn_log.monotoneOn havg_pos hcomb_pos havg

/-- At a point where `ψ x ≠ 0`, the gradient of the logarithmic transform of `ψ`
is the gradient of `ψ` scaled by `(ψ x)⁻¹`. -/
theorem HasGradientAt.logarithmicTransform
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : E → ℝ} {g x : E} (hψ : HasGradientAt ψ g x) (hne : ψ x ≠ 0) :
    HasGradientAt (_root_.logarithmicTransform ψ) ((ψ x)⁻¹ • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hψ.hasFDerivAt.log hne
