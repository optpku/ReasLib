/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.PoissonDifference
public import ReasLib.Probability.Distributions.Poisson.Moments
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moment and cumulant transforms of Poisson differences

The moment-generating function of the difference of independent Poisson
counts of rates `a` and `b` is the product of their transforms at `u`
and `-u`. For equal rates `t / 2` it is `exp (t * (cosh u - 1))`,
so the cumulant-generating function is `t * (cosh u - 1)`.
-/

public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace ProbabilityTheory

/-- The moment-generating function of the real-cast difference of independent Poisson
counts of rates `a` and `b` is the product of their transforms at slopes `u` and `-u`. -/
theorem mgf_poissonDifferenceLaw (a b : ℝ≥0) (u : ℝ) :
    mgf (fun z : ℤ ↦ (z : ℝ)) (poissonDifferenceLaw a b) u =
      Real.exp ((a : ℝ) * (Real.exp u - 1) + (b : ℝ) * (Real.exp (-u) - 1)) := by
  rw [poissonDifferenceLaw_eq_map_prod]
  let sub : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - p.2
  have hsub : Measurable sub := measurable_of_countable _
  have hexp :
      AEStronglyMeasurable (fun z : ℤ ↦ Real.exp (u * (z : ℝ)))
        (((poissonMeasure a).prod (poissonMeasure b)).map sub) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [mgf_map (Y := sub) (X := fun z : ℤ ↦ (z : ℝ)) hsub.aemeasurable hexp]
  calc
    mgf ((fun z : ℤ ↦ (z : ℝ)) ∘ sub) ((poissonMeasure a).prod (poissonMeasure b)) u =
        ∫ p, Real.exp (u * (p.1 : ℝ)) * Real.exp (-u * (p.2 : ℝ))
          ∂((poissonMeasure a).prod (poissonMeasure b)) := by
      refine integral_congr_ae ?_
      filter_upwards with p
      simp only [Function.comp_apply, sub, Int.cast_sub, Int.cast_natCast, ← Real.exp_add]
      congr 1
      ring
    _ = mgf (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure a) u *
        mgf (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure b) (-u) :=
      integral_prod_mul (f := fun n : ℕ ↦ Real.exp (u * (n : ℝ)))
        (g := fun n : ℕ ↦ Real.exp (-u * (n : ℝ)))
    _ = _ := by rw [mgf_cast_poissonMeasure, mgf_cast_poissonMeasure, ← Real.exp_add]

/-- The moment-generating function of the symmetric Poisson difference over time `t` at
slope `u` is `exp (t * (cosh u - 1))`. -/
theorem mgf_symmetricPoissonDifferenceLaw (t : ℝ≥0) (u : ℝ) :
    mgf (fun z : ℤ ↦ (z : ℝ)) (symmetricPoissonDifferenceLaw t) u =
      Real.exp ((t : ℝ) * (Real.cosh u - 1)) := by
  rw [symmetricPoissonDifferenceLaw, mgf_poissonDifferenceLaw]
  congr 1
  rw [NNReal.coe_div, Real.cosh_eq]
  norm_num
  ring

/-- The real-cast symmetric Poisson difference over elapsed time `t` has cumulant-generating
function `u ↦ t (cosh u - 1)`. -/
theorem cgf_symmetricPoissonDifferenceLaw
    (t : NNReal) (u : ℝ) :
    cgf (fun z : ℤ ↦ (z : ℝ)) (symmetricPoissonDifferenceLaw t) u =
      (t : ℝ) * (Real.cosh u - 1) := by
  -- Proof comment: the previous mgf computation is already an exact exponential, so taking
  -- logarithms yields the cgf immediately.
  rw [cgf, mgf_symmetricPoissonDifferenceLaw, Real.log_exp]

end ProbabilityTheory
