/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.IdentDistrib
public import ReasLib.MeasureTheory.Function.UniformIntegrable
public import ReasLib.Probability.Moments.Variance

import ReasLib.MeasureTheory.Function.L2
import Mathlib.Tactic.NormNum

/-!
# Uniform integrability from moment bounds

Uniform bounds on the absolute values of the means and on the extended
variances give uniform integrability in `L¹` on a probability space.
For identically distributed real variables with a finite absolute moment
of order `p ≥ 1`, the absolute `p`th powers of their Cesàro averages
are uniformly integrable as well.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 6 and 20.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {ι : Type v}
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A family of almost everywhere strongly measurable real random variables on a probability
space is uniformly integrable if their absolute expectations and extended variances have
separate uniform finite bounds. Both bounds are given by nonnegative reals. -/
theorem uniformIntegrable_of_bounded_expectation_and_evariance
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEStronglyMeasurable (X i) P)
    (h_mean_bdd : ∃ C : NNReal, ∀ i, |P[X i]| ≤ (C : ℝ))
    (h_evar_bdd : ∃ C : NNReal, ∀ i, eVar[X i; P] ≤ (C : ENNReal)) :
    UniformIntegrable X 1 P := by
  obtain ⟨Cm, hCm⟩ := h_mean_bdd
  obtain ⟨Cv, hCv⟩ := h_evar_bdd
  let M : ℝ := (Cm : ℝ) ^ 2 + (Cv : ℝ)
  let C : NNReal := ⟨Real.sqrt M, Real.sqrt_nonneg M⟩
  have hLp : ∀ i, MemLp (X i) 2 P := fun i ↦
    memLp_two_of_evariance_le (hX_meas i) (hCv i)
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  refine uniformIntegrable_of_bounded_memLp_family_of_one_lt P
    (show (1 : ℝ) < 2 by norm_num) (by simpa only [htwo] using hLp) ⟨C, ?_⟩
  intro i
  rw [htwo]
  calc
    eLpNorm (X i) 2 P ≤ ENNReal.ofReal (Real.sqrt M) :=
      eLpNorm_two_le_of_integral_sq_le P (hLp i)
        (integral_sq_le_sq_mean_bound_add_evariance_bound (hX_meas i) (hCm i) (hCv i))
    _ = (C : ENNReal) := ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg M)

/-- For identically distributed real random variables on a probability space, a finite
`p`-th absolute moment with `1 ≤ p` implies uniform integrability of the `p`-th
powers of the absolute values of their Cesàro averages. The average uses the first
`n` terms starting at index zero, and its zeroth term is zero by the convention `0 / 0 = 0`. -/
theorem uniformIntegrable_abs_rpow_cesaro_of_identDistrib
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) (X : ℕ → Ω → ℝ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hXp : Integrable (fun ω ↦ |X 0 ω| ^ p) μ) :
    UniformIntegrable
      (fun n ω ↦ |((∑ k ∈ Finset.range n, X k ω) / (n : ℝ))| ^ p) 1 μ := by
  let q := ENNReal.ofReal p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_one : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  have hq_ne_zero : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hq_ne_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hX0_memLp : MemLp (X 0) q μ := by
    refine (integrable_norm_rpow_iff (hident 0).aestronglyMeasurable_fst hq_ne_zero hq_ne_top).mp ?_
    simpa only [q, Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using hXp
  have hX_ui := MemLp.uniformIntegrable_of_identDistrib hq_one hq_ne_top hX0_memLp hident
  have hA_ui := uniformIntegrable_average_real hq_one hX_ui
  simpa only [Real.norm_eq_abs, Pi.div_apply, Finset.sum_apply, Pi.natCast_apply] using
    hA_ui.norm_rpow hp_pos

end ProbabilityTheory
