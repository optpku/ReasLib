/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Density of real simple functions in Lᵖ

For 1 ≤ p < ∞, a real-valued simple function whose nonzero set has finite measure
defines a class in Lᵖ that agrees with it almost everywhere. The image of these
functions is the dense subgroup of simple functions in Lᵖ.
-/

open scoped MeasureTheory ENNReal

namespace MeasureTheory.SimpleFunc

noncomputable section

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {p : ℝ≥0∞} {μ : Measure Ω}

private theorem hp_ne_zero [Fact (1 ≤ p)] : p ≠ 0 :=
  ne_of_gt <| lt_of_lt_of_le zero_lt_one Fact.out

/-- A real-valued simple function with finite-measure nonzero set defines an element of the
subgroup `Lp.simpleFunc ℝ p μ` for `1 ≤ p < ∞`. -/
private abbrev toLpSimpleFuncFinMeasSupp (p : ℝ≥0∞) (μ : Measure Ω) [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞) : {g : SimpleFunc Ω ℝ // g.FinMeasSupp μ} → Lp.simpleFunc ℝ p μ :=
  fun g ↦ g.1.toLp ((memLp_iff_finMeasSupp hp_ne_zero hp_ne_top).2 g.2)

/-- For `1 ≤ p < ∞`, the canonical map sends a real-valued simple function whose nonzero set
has finite `μ`-measure to its equivalence class in `L^p(μ)`. -/
public abbrev toLpFinMeasSupp (p : ℝ≥0∞) (μ : Measure Ω) [Fact (1 ≤ p)]
    (hp_ne_top : p ≠ ∞) : {g : SimpleFunc Ω ℝ // g.FinMeasSupp μ} → Lp ℝ p μ :=
  fun g ↦ (g.1.toLp ((memLp_iff_finMeasSupp
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))) hp_ne_top).2 g.2) : Lp ℝ p μ)

-- The simple representative of the subgroup element agrees almost everywhere with both
-- the class and the original simple function.
/-- For `1 ≤ p < ∞`, the `L^p(μ)` class of a real-valued simple function whose nonzero set has
finite `μ`-measure agrees with that function `μ`-almost everywhere. -/
public theorem toLpFinMeasSupp_ae_eq [Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞)
    (g : {g : SimpleFunc Ω ℝ // g.FinMeasSupp μ}) :
    toLpFinMeasSupp p μ hp_ne_top g =ᵐ[μ] g.1 := by
  exact (Lp.simpleFunc.toSimpleFunc_eq_toFun
    (toLpSimpleFuncFinMeasSupp p μ hp_ne_top g)).symm.trans
    (Lp.simpleFunc.toSimpleFunc_toLp g.1
      ((memLp_iff_finMeasSupp hp_ne_zero hp_ne_top).2 g.2))

private theorem range_toLpFinMeasSupp [Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞) :
    Set.range (toLpFinMeasSupp p μ hp_ne_top) = (Lp.simpleFunc ℝ p μ : Set (Lp ℝ p μ)) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact (toLpSimpleFuncFinMeasSupp p μ hp_ne_top g).2
  · intro hf
    refine ⟨⟨Lp.simpleFunc.toSimpleFunc ⟨f, hf⟩, ?_⟩, ?_⟩
    · exact (memLp_iff_finMeasSupp hp_ne_zero hp_ne_top).1 (Lp.simpleFunc.memLp ⟨f, hf⟩)
    · exact congrArg (fun h : Lp.simpleFunc ℝ p μ ↦ (h : Lp ℝ p μ))
        (Lp.simpleFunc.toLp_toSimpleFunc ⟨f, hf⟩)

-- For finite nonzero exponents, `MemLp` and `FinMeasSupp` agree for simple functions.
-- The range is therefore the carrier of the dense subgroup `Lp.simpleFunc ℝ p μ`.
/-- For `1 ≤ p < ∞`, the image in `L^p(μ)` of the real-valued simple functions whose nonzero
sets have finite `μ`-measure is dense. -/
public theorem dense_range_toLpFinMeasSupp [Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞) :
    Dense (Set.range (toLpFinMeasSupp p μ hp_ne_top)) := by
  rw [range_toLpFinMeasSupp hp_ne_top]
  exact Lp.simpleFunc.dense hp_ne_top

end

end MeasureTheory.SimpleFunc
