/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Algorithms.MethodRadiusBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative accuracy for the direct-structure method

Given an inverse-linear objective gap estimate at the a priori radius
`f x₀ / γ₀`, the iterate at `⌊2 / (α² δ)⌋` has objective value at most
`(1 + δ) * fStar`. The stage estimate and the lower bound by the infimum
imply that `fStar` is nonnegative, so the bound on the gap coefficient
gives the stated relative accuracy.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 7.
-/

public section

namespace ReasLib.Optimization.DirectStructure

/-- For positive `α` and `δ`, the inverse-linear coefficient at the natural floor of
`2 / (α² * δ)` is at most `δ`. -/
private lemma chosenDirectStructureCoefficientLeDelta
    (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    2 / (α ^ (2 : ℕ) * ((Nat.floor (2 / (α ^ (2 : ℕ) * δ)) : ℕ) + 1 : ℝ)) ≤ δ := by
  let N : ℕ := Nat.floor (2 / (α ^ (2 : ℕ) * δ))
  have hFloor : (2 / (α ^ (2 : ℕ) * δ) : ℝ) < (N : ℝ) + 1 := by
    -- The floor inequality identifies the lower bound on `N + 1` used in the source proof.
    simpa [N] using Nat.lt_floor_add_one (2 / (α ^ (2 : ℕ) * δ) : ℝ)
  have hDenom_pos : 0 < α ^ (2 : ℕ) * δ := by
    positivity
  have hCoeffDenom_pos : 0 < α ^ (2 : ℕ) * ((N : ℝ) + 1) := by
    positivity
  have hMul : 2 < ((N : ℝ) + 1) * (α ^ (2 : ℕ) * δ) := by
    -- Multiplying by the positive denominator turns the floor estimate into the product bound.
    exact (div_lt_iff₀ hDenom_pos).1 hFloor
  have hMul' : 2 < δ * (α ^ (2 : ℕ) * ((N : ℝ) + 1)) := by
    -- Reordering the product exposes the exact denominator used in the coefficient.
    calc
      2 < ((N : ℝ) + 1) * (α ^ (2 : ℕ) * δ) := hMul
      _ = δ * (α ^ (2 : ℕ) * ((N : ℝ) + 1)) := by ring
  have hMul'' : 2 < δ * (α ^ (2 : ℕ) * ((N : ℝ) + 1)) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hMul'
  have hMain : 2 / (α ^ (2 : ℕ) * ((N : ℝ) + 1)) < δ := by
    -- Dividing by the positive coefficient denominator gives the desired scalar bound.
    exact (div_lt_iff₀ hCoeffDenom_pos).2 hMul''
  simpa [N] using hMain.le

/-- If `fStar` is the infimum of `f` and some value of `f` is at most
`fStar + c * fStar` for positive `c`, then `fStar` is nonnegative. -/
private lemma optimalValueNonneg_ofIsGLBUpperBound
    {X : Type*} (f : X → ℝ) (x : X) (fStar c : ℝ)
    (hOptimalValue : IsGLB (Set.range f) fStar)
    (hc : 0 < c)
    (hx : f x ≤ fStar + c * fStar) :
    0 ≤ fStar := by
  have hx_mem_range : f x ∈ Set.range f := by
    -- The chosen point contributes a concrete function value to the range.
    exact ⟨x, rfl⟩
  have hLower : fStar ≤ f x := by
    -- The `IsGLB` hypothesis makes `fStar` a lower bound for every value in the range.
    exact hOptimalValue.1 hx_mem_range
  have hMul_nonneg : 0 ≤ c * fStar := by
    -- Comparing the lower and upper bounds isolates the error term.
    linarith
  -- Positivity of the coefficient transfers nonnegativity back to `fStar`.
  have hMul_nonneg' : 0 ≤ fStar * c := by
    simpa [mul_comm] using hMul_nonneg
  exact nonneg_of_mul_nonneg_left hMul_nonneg' hc

-- Proof sketch: evaluate the assumed stagewise estimate at
-- `N = Nat.floor (2 / (α ^ (2 : ℕ) * δ))`. The floor inequality implies
-- `2 / (α ^ (2 : ℕ) * (N + 1 : ℝ)) ≤ δ`, so the additive error term is at most `δ * fStar`.
-- The infimum property makes `fStar` a lower bound; comparing it with the
-- stagewise estimate at the chosen iterate supplies the nonnegativity needed for the scalar step.
/-- If `f : ℝⁿ → ℝ` is convex, `α > 0`, `γ0 > 0`,
`0 < δ < 1`, `fStar` is the infimum value of `f`, and every
direct-structure iterate at radius
`r = aPrioriRadiusEstimate f γ0 x0 = f x0 / γ0` satisfies the inverse-linear estimate
`f (S k r) ≤ fStar + (2 / (α² * (k + 1))) * fStar`, then the iterate with index
`N = Nat.floor (2 / (α² * δ))` satisfies `f (S N r) ≤ (1 + δ) * fStar`. -/
theorem value_le_one_add_mul_optimal_value
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : ℕ → ℝ → EuclideanSpace ℝ (Fin n))
    (x0 : EuclideanSpace ℝ (Fin n)) (α γ0 δ fStar : ℝ)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hα : 0 < α) (hγ0 : 0 < γ0) (hδ : 0 < δ) (hδ_lt_one : δ < 1)
    (hOptimalValue : IsGLB (Set.range f) fStar)
    (hEstimate :
      ∀ k : ℕ,
        f (S k (aPrioriRadiusEstimate f γ0 x0)) ≤
          fStar + (2 / (α ^ (2 : ℕ) * (k + 1 : ℝ))) * fStar) :
    f (S (Nat.floor (2 / (α ^ (2 : ℕ) * δ))) (aPrioriRadiusEstimate f γ0 x0)) ≤
      (1 + δ) * fStar := by
  let N : ℕ := Nat.floor (2 / (α ^ (2 : ℕ) * δ))
  let c : ℝ := 2 / (α ^ (2 : ℕ) * (N + 1 : ℝ))
  have hCoeff : c ≤ δ := by
    -- The floor choice of `N` gives exactly the coefficient bound needed at stage `N`.
    simpa [c, N] using chosenDirectStructureCoefficientLeDelta α δ hα hδ
  have hCoeff_pos : 0 < c := by
    -- The coefficient is positive because both `α` and `N + 1` are positive.
    dsimp [c]
    positivity
  have hStageEstimate : f (S N (aPrioriRadiusEstimate f γ0 x0)) ≤ fStar + c * fStar := by
    -- Specializing the stagewise estimate at stage `N` isolates the one-step additive error term.
    simpa [c] using hEstimate N
  have hfStar_nonneg : 0 ≤ fStar := by
    -- The optimal-value lower bound and the stage estimate force the infimum to be
    -- nonnegative, which is exactly what the scalar comparison needs.
    exact optimalValueNonneg_ofIsGLBUpperBound
      f (S N (aPrioriRadiusEstimate f γ0 x0)) fStar c hOptimalValue hCoeff_pos hStageEstimate
  have hScaled : c * fStar ≤ δ * fStar := by
    -- Scaling the coefficient bound by the nonnegative optimal value preserves the inequality.
    exact mul_le_mul_of_nonneg_right hCoeff hfStar_nonneg
  -- The final `calc` chain replaces the stagewise coefficient by `δ` and rewrites the target.
  calc
    f (S N (aPrioriRadiusEstimate f γ0 x0)) ≤ fStar + c * fStar := hStageEstimate
    _ ≤ fStar + δ * fStar := by
      simpa [add_assoc, add_left_comm, add_comm] using add_le_add_left hScaled fStar
    _ = (1 + δ) * fStar := by
      ring

end ReasLib.Optimization.DirectStructure

end
