/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The Bernoulli rate function for symmetric signs

On `[-1, 1]` the finite branch of the rate function for symmetric signs is
`log 2` minus the binary entropy at `(1 + x) / 2`. It is continuous
and strictly convex on this interval, decreases on the left half, and
increases on the right half. Its value is zero at the origin and `log 2`
at both endpoints.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

@[expose] public section

open Set

noncomputable section

namespace ProbabilityTheory

/-- The finite-value branch of the Bernoulli Cramér rate function, namely
`((1 + x) log (1 + x) + (1 - x) log (1 - x)) / 2`. -/
def bernoulliCramerRateFunction (x : ℝ) : ℝ :=
  ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2

/-- The Bernoulli Cramér rate function is continuous on all of `ℝ`. -/
lemma continuous_bernoulliCramerRateFunction :
    Continuous bernoulliCramerRateFunction := by
  -- Each affine-log summand is continuous by composing
  -- `Real.continuous_mul_log` with an affine map.
  have hPlus : Continuous fun x : ℝ ↦ (1 + x) * Real.log (1 + x) := by
    exact Real.continuous_mul_log.comp' (f := fun x : ℝ ↦ 1 + x) (continuous_const.add continuous_id)
  have hMinus : Continuous fun x : ℝ ↦ (1 - x) * Real.log (1 - x) := by
    exact Real.continuous_mul_log.comp' (f := fun x : ℝ ↦ 1 - x) (continuous_const.sub continuous_id)
  -- Summing the two terms and dividing by `2` preserves continuity.
  unfold bernoulliCramerRateFunction
  exact (hPlus.add hMinus).div_const (2 : ℝ)

/-- The Bernoulli Cramér rate function is `log 2 - binEntropy` after the
half-affine change of variables. -/
lemma bernoulliCramerRateFunction_eq_log_two_sub_binEntropy (x : ℝ) :
    bernoulliCramerRateFunction x = Real.log 2 - Real.binEntropy ((1 + x) / 2) := by
  let p : ℝ := (1 + x) / 2
  have hPlus : 1 + x = 2 * p := by
    dsimp [p]
    ring
  have hMinus : 1 - x = 2 * (1 - p) := by
    dsimp [p]
    ring
  have hTwo : Real.negMulLog 2 = -2 * Real.log 2 := by
    simp [Real.negMulLog]
  -- Rewrite the explicit formula through `Real.negMulLog_mul`, which is stable at the endpoints.
  calc
    bernoulliCramerRateFunction x
        = ((2 * p) * Real.log (2 * p) + (2 * (1 - p)) * Real.log (2 * (1 - p))) / 2 := by
            rw [bernoulliCramerRateFunction, hPlus, hMinus]
    _ = (-Real.negMulLog (2 * p) + -Real.negMulLog (2 * (1 - p))) / 2 := by
          simp [Real.negMulLog]
    _ = (-(p * Real.negMulLog 2 + 2 * Real.negMulLog p) -
          ((1 - p) * Real.negMulLog 2 + 2 * Real.negMulLog (1 - p))) / 2 := by
          rw [Real.negMulLog_mul 2 p, Real.negMulLog_mul 2 (1 - p)]
          ring
    _ = Real.log 2 - (Real.negMulLog p + Real.negMulLog (1 - p)) := by
          rw [hTwo]
          ring
    _ = Real.log 2 - Real.binEntropy p := by
          rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    _ = Real.log 2 - Real.binEntropy ((1 + x) / 2) := by
          rfl

/-- With the convention `0 log 0 = 0`, the restriction of the Bernoulli Cramér rate function to
`[-1,1]` is continuous. -/
theorem bernoulliCramerRateFunction_continuousOn :
    ContinuousOn bernoulliCramerRateFunction (Icc (-1 : ℝ) 1) := by
  -- Restrict the global continuity companion to the closed interval.
  exact continuous_bernoulliCramerRateFunction.continuousOn

/-- The Bernoulli Cramér rate function takes the endpoint value `log 2` at `-1`. -/
theorem bernoulliCramerRateFunction_neg_one :
    bernoulliCramerRateFunction (-1) = Real.log 2 := by
  -- Evaluate the entropy normal form at the left endpoint, where the entropy parameter is `0`.
  simpa using bernoulliCramerRateFunction_eq_log_two_sub_binEntropy (-1)

/-- The Bernoulli Cramér rate function takes the endpoint value `log 2` at `1`. -/
theorem bernoulliCramerRateFunction_one :
    bernoulliCramerRateFunction 1 = Real.log 2 := by
  -- Evaluate the entropy normal form at the right endpoint, where the entropy parameter is `1`.
  simpa using bernoulliCramerRateFunction_eq_log_two_sub_binEntropy 1

/-- The Bernoulli Cramér rate function is strictly convex on `[-1,1]`. -/
theorem bernoulliCramerRateFunction_strictConvexOn :
    StrictConvexOn ℝ (Icc (-1 : ℝ) 1) bernoulliCramerRateFunction := by
  have hConcave :
    StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ Real.binEntropy ((1 + x) / 2)) := by
    refine ⟨convex_Icc (-1 : ℝ) 1, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hx' : (1 + x) / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hx.1, hx.2]
    have hy' : (1 + y) / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hy.1, hy.2]
    have hxy' : (1 + x) / 2 ≠ (1 + y) / 2 := by
      intro hHalf
      apply hxy
      linarith
    have hAffine :
        a * ((1 + x) / 2) + b * ((1 + y) / 2) = (1 + (a * x + b * y)) / 2 := by
      have hSum : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
        nlinarith [hab]
      calc
        a * ((1 + x) / 2) + b * ((1 + y) / 2) = (a * (1 + x) + b * (1 + y)) / 2 := by ring
        _ = (1 + (a * x + b * y)) / 2 := by rw [hSum]
    -- Apply strict concavity of `Real.binEntropy` after identifying the affine coordinate.
    simpa [smul_eq_mul, hAffine] using Real.strictConcave_binEntropy.2 hx' hy' hxy' ha hb hab
  have hConvex :
      StrictConvexOn ℝ (Icc (-1 : ℝ) 1)
        ((fun x : ℝ ↦ -Real.binEntropy ((1 + x) / 2)) + fun _ ↦ Real.log 2) := by
    exact hConcave.neg.add_const (Real.log 2)
  -- The rewritten normal form agrees with the original rate function on the whole interval.
  refine hConvex.congr ?_
  intro x hx
  simpa [Pi.add_apply, sub_eq_add_neg, add_comm] using
    (bernoulliCramerRateFunction_eq_log_two_sub_binEntropy x).symm

/-- The Bernoulli Cramér rate function vanishes at the origin. -/
theorem bernoulliCramerRateFunction_zero :
    bernoulliCramerRateFunction 0 = 0 := by
  have hHalf : ((1 : ℝ) + 0) / 2 = (2 : ℝ)⁻¹ := by
    norm_num
  -- Evaluate the entropy normal form at the symmetric point `p = 1 / 2`.
  rw [bernoulliCramerRateFunction_eq_log_two_sub_binEntropy 0, hHalf, Real.binEntropy_two_inv]
  ring

/-- The Bernoulli Cramér rate function is monotone increasing on `[0,1]`. -/
theorem bernoulliCramerRateFunction_monotoneOn_nonneg :
    MonotoneOn bernoulliCramerRateFunction (Icc (0 : ℝ) 1) := by
  have hBinEntropyAnti : StrictAntiOn Real.binEntropy (Icc (1 / 2 : ℝ) 1) := by
    simpa using Real.binEntropy_strictAntiOn
  have hHalfMono : StrictMonoOn (fun x : ℝ ↦ (1 + x) / 2) (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    linarith
  have hHalfMaps : MapsTo (fun x : ℝ ↦ (1 + x) / 2) (Icc (0 : ℝ) 1) (Icc (1 / 2 : ℝ) 1) := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hEntropyAnti :
      StrictAntiOn (fun x : ℝ ↦ Real.binEntropy ((1 + x) / 2)) (Icc (0 : ℝ) 1) := by
    exact hBinEntropyAnti.comp_strictMonoOn hHalfMono hHalfMaps
  -- The entropy normal form turns decreasing entropy on `[1/2, 1]`
  -- into increasing rate on `[0, 1]`.
  intro x hx y hy hxy
  rw [bernoulliCramerRateFunction_eq_log_two_sub_binEntropy x,
    bernoulliCramerRateFunction_eq_log_two_sub_binEntropy y]
  have hEntropyLe := hEntropyAnti.antitoneOn hx hy hxy
  linarith

/-- The Bernoulli Cramér rate function is monotone decreasing on `[-1,0]`. -/
theorem bernoulliCramerRateFunction_antitoneOn_nonpos :
    AntitoneOn bernoulliCramerRateFunction (Icc (-1 : ℝ) 0) := by
  have hBinEntropyMono : StrictMonoOn Real.binEntropy (Icc (0 : ℝ) (1 / 2 : ℝ)) := by
    simpa using Real.binEntropy_strictMonoOn
  have hHalfMono : StrictMonoOn (fun x : ℝ ↦ (1 + x) / 2) (Icc (-1 : ℝ) 0) := by
    intro x hx y hy hxy
    linarith
  have hHalfMaps : MapsTo (fun x : ℝ ↦ (1 + x) / 2) (Icc (-1 : ℝ) 0) (Icc (0 : ℝ) (1 / 2 : ℝ)) := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hEntropyMono :
      StrictMonoOn (fun x : ℝ ↦ Real.binEntropy ((1 + x) / 2)) (Icc (-1 : ℝ) 0) := by
    exact hBinEntropyMono.comp hHalfMono hHalfMaps
  -- The entropy normal form turns increasing entropy on `[-1, 0]`
  -- into decreasing rate on `[-1, 0]`.
  intro x hx y hy hxy
  rw [bernoulliCramerRateFunction_eq_log_two_sub_binEntropy x,
    bernoulliCramerRateFunction_eq_log_two_sub_binEntropy y]
  have hEntropyLe := hEntropyMono.monotoneOn hx hy hxy
  linarith

end ProbabilityTheory
