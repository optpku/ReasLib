/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.TotalVariation
public import ReasLib.MeasureTheory.Function.Lp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distributional total variation on Lᵖ

On a finite-measure open Euclidean domain with 1 ≤ p, total variation pulls
back along the canonical inclusion into L¹. It is lower semicontinuous and
satisfies a midpoint bound at finite-variation endpoints.
-/

public section

namespace VariationalRegularization

variable {d : ℕ}
variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

/-- On a finite-measure domain, total variation along the inclusion from Lᵖ
to L¹ is lower semicontinuous in the strong Lᵖ topology. -/
theorem totalVariation_inclusion_lowerSemicontinuous :
    LowerSemicontinuous (fun f : MeasureTheory.Lp ℝ p (domainMeasure Ω) ↦
      totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) f)) := by
  simpa only [Function.comp_def, MeasureTheory.Lp.inclusionContinuousLinear_apply] using
    (totalVariation_lowerSemicontinuous (Ω := Ω)).comp
      (MeasureTheory.Lp.continuous_inclusion (domainMeasure Ω)
        (show (1 : ENNReal) ≤ p from Fact.out))

/-- The total variation of the included L¹ function is recovered from its real
value when it is finite. -/
theorem totalVariation_inclusion_coe_toReal {f : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hf : totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) ≠ ⊤) :
    ((totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f)).toReal : EReal) = totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) :=
  EReal.coe_toReal hf (ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (totalVariation_nonneg _)))

/-- At the midpoint of two Lᵖ functions of finite total variation, total
variation is bounded above by the mean of the two endpoint variations. -/
theorem totalVariation_inclusion_midpoint_le (x y : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (hx : totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) x) ≠ ⊤) (hy : totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) y) ≠ ⊤) :
    totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ≤
      (((totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) x)).toReal + (totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) y)).toReal) / 2 : ℝ) := by
  have hinclusion :
      MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
        (1 / 2 : ℝ) • MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) x +
          (1 / 2 : ℝ) • MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out) y := by
    simp only [← MeasureTheory.Lp.inclusionContinuousLinear_apply, map_add, map_smul]
  rw [hinclusion]
  calc
    _ ≤ totalVariation ((1 / 2 : ℝ) • MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) x) +
        totalVariation ((1 / 2 : ℝ) • MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) y) := totalVariation_add_le _ _
    _ ≤ ((‖(1 / 2 : ℝ)‖ : ℝ) : EReal) * totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) x) +
        ((‖(1 / 2 : ℝ)‖ : ℝ) : EReal) * totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) y) :=
      add_le_add (totalVariation_smul_le _ _) (totalVariation_smul_le _ _)
    _ = _ := by
      rw [← totalVariation_inclusion_coe_toReal hx, ← totalVariation_inclusion_coe_toReal hy]
      norm_num only [Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      simp only [EReal.toReal_coe]
      norm_cast
      ring

end VariationalRegularization
