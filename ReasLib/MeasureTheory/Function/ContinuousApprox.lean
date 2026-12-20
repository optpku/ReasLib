/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous approximation in `Lᵖ(ℝ)`

For a real exponent `p ≥ 1`, a real-valued function in `Lᵖ` for Lebesgue
measure on the real line admits a continuous approximant with `Lᵖ` error
strictly below any prescribed positive tolerance. The proof uses smooth
compactly supported approximation at half that tolerance.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MemLp

/-- For a real exponent `p ≥ 1`, every real-valued `L^p` function on `ℝ` with respect to
Lebesgue measure admits a continuous real-valued approximant whose `eLpNorm` error is
strictly below any positive tolerance `ε`. -/
theorem exists_continuous_eLpNorm_sub_lt
    {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℝ,
      Continuous h ∧ eLpNorm (f - h) (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := div_pos hε two_pos
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  -- Approximate by a smooth compactly supported function at half the tolerance.
  obtain ⟨h, _hh_compact, hh_smooth, hh_le⟩ :=
    MeasureTheory.MemLp.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp' hf hε₂
  have hhalf_lt : ε / 2 < ε := half_lt_self_iff.mpr hε
  have hε₂_lt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).2 hhalf_lt
  exact ⟨h, hh_smooth.continuous, lt_of_le_of_lt hh_le hε₂_lt⟩

end MeasureTheory.MemLp
