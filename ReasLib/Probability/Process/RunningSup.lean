module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

/-!
# Running suprema of absolute process values

The running absolute supremum of a real-valued process up to time `T` is the
extended nonnegative supremum of the absolute values on `[0, T]`. It bounds
all values on this interval, including the terminal value. For a nonnegative
exponent, the corresponding terminal absolute moment is bounded by the moment
of the running supremum.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

open MeasureTheory
open scoped ENNReal NNReal MeasureTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {Ω : Type u}

/-- The running supremum `|X|*_T` of a real-valued continuous-time process on the interval
`[0, T]`, represented canonically as an `ℝ≥0∞`-valued interval supremum. -/
@[expose] public def runningAbsSup (X : NNReal → Ω → ℝ) (T : NNReal) : Ω → ℝ≥0∞ :=
  fun ω ↦ ⨆ t : Set.Icc (0 : NNReal) T, ENNReal.ofReal |X t ω|

-- Proof sketch: unfold `|X|*_T`; the statement is exactly its defining equation.
/-- Unfolding formula for the running supremum `|X|*_T`. -/
public theorem runningAbsSup_apply (X : NNReal → Ω → ℝ) (T : NNReal) (ω : Ω) :
    runningAbsSup X T ω =
      ⨆ t : Set.Icc (0 : NNReal) T, ENNReal.ofReal |X t ω| :=
  rfl

/-- At every time in `[0, T]`, the absolute process value is bounded by its running supremum. -/
public theorem abs_le_runningAbsSup (X : NNReal → Ω → ℝ) (T : NNReal) (ω : Ω)
    {t : NNReal} (ht : t ∈ Set.Icc 0 T) :
    ENNReal.ofReal |X t ω| ≤ runningAbsSup X T ω := by
  rw [runningAbsSup_apply]
  exact le_iSup (fun s : Set.Icc (0 : NNReal) T ↦ ENNReal.ofReal |X s ω|) ⟨t, ht⟩

/-- The terminal absolute value at time `T` is one of the values
entering the running supremum on `[0, T]`. -/
public lemma terminalAbs_le_runningAbsSup
    (X : NNReal → Ω → ℝ) (T : NNReal) (ω : Ω) :
    ENNReal.ofReal |X T ω| ≤ runningAbsSup X T ω := by
  -- Proof comment: evaluate the interval supremum at the endpoint `T`.
  exact abs_le_runningAbsSup X T ω ⟨bot_le, le_rfl⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

-- Proof sketch: for every sample point `ω`, the terminal value `|X T ω|` is one of the values
-- whose supremum defines `|X|*_T ω`, so monotonicity of `x ↦ x^p` on `ℝ≥0∞` for `p ≥ 0` gives
-- `|X T ω|^p ≤ (|X|*_T ω)^p`; integrate this pointwise inequality.
/-- For every nonnegative exponent `p`, the terminal absolute `p`-th moment is bounded
by the `p`-th moment of the running absolute supremum. -/
public theorem terminalMoment_le_runningAbsSupMoment
    {p : ℝ} (hp : 0 ≤ p) (X : NNReal → Ω → ℝ) (T : NNReal) :
    ∫⁻ ω, ENNReal.ofReal (Real.rpow |X T ω| p) ∂μ ≤
      ∫⁻ ω, runningAbsSup X T ω ^ p ∂μ := by
  -- Proof comment: integrate the pointwise comparison between the terminal value and the running
  -- supremum.
  refine MeasureTheory.lintegral_mono fun ω ↦ ?_
  calc
    ENNReal.ofReal (Real.rpow |X T ω| p)
        = (ENNReal.ofReal |X T ω|) ^ p := by
            simpa using (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (X T ω)) hp).symm
    _ ≤ runningAbsSup X T ω ^ p := by
      exact ENNReal.rpow_le_rpow (terminalAbs_le_runningAbsSup X T ω) hp

end ProbabilityTheory
