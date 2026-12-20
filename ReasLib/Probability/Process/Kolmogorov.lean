/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Kolmogorov moment bounds and convergence in measure

A Kolmogorov increment bound implies convergence in measure of the process
coordinates along any convergent filter of indices. On a nonnegative time
interval `[0, T]`, the finite-interval condition bounds the moment of order
`α` of the increment distance by a constant times the time distance raised
to `1 + β`, where both `α` and `β` are positive.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [PseudoEMetricSpace E]
variable {μ : Measure Ω}

/-- Under the Kolmogorov condition, sampling a process along any convergent filter of
indices gives convergence in measure to the process at the limiting index. -/
theorem IsKolmogorovProcess.tendstoInMeasure
    {T ι : Type*} [PseudoEMetricSpace T] {X : T → Ω → E} {p q : ℝ} {C : ℝ≥0}
    (h : IsKolmogorovProcess X μ p q C) {s : ι → T} {l : Filter ι} {t : T}
    (hs : Filter.Tendsto s l (nhds t)) :
    TendstoInMeasure μ (fun i ↦ X (s i)) l (X t) := by
  refine tendstoInMeasure_of_ne_top fun ε hε hεtop ↦ ?_
  -- The Markov threshold is a positive finite power of ε.
  let δ := ε ^ p
  have hδne0 : δ ≠ 0 := (ENNReal.rpow_pos hε hεtop).ne'
  have hδnetop : δ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg h.p_pos.le hεtop
  -- As the sampling indices tend to t, their extended distance to t tends to zero.
  have hdist : Filter.Tendsto (fun i ↦ edist (s i) t) l (nhds 0) := by
    simpa using hs.edist (tendsto_const_nhds (x := t))
  -- The positive moment-bound exponent makes the Markov upper bound tend to zero.
  have hupper :
      Filter.Tendsto (fun i ↦ ((C : ℝ≥0∞) / δ) * edist (s i) t ^ q) l (nhds 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (ENNReal.div_ne_top ENNReal.coe_ne_top hδne0) h.q_pos).comp hdist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ zero_le) ?_
  intro i
  -- The measurable increment distance remains measurable after taking its power.
  have hmeas : AEMeasurable (fun ω ↦ edist (X (s i) ω) (X t ω) ^ p) μ :=
    (h.measurable_edist (s := s i) (t := t)).aemeasurable.pow_const p
  -- Raising the distance threshold to p gives the superlevel set for Markov's inequality.
  have hsubset :
      {ω | ε ≤ edist (X (s i) ω) (X t ω)} ⊆ {ω | δ ≤ edist (X (s i) ω) (X t ω) ^ p} :=
    fun _ hω ↦ ENNReal.rpow_le_rpow hω h.p_pos.le
  calc
    μ {ω | ε ≤ edist (X (s i) ω) (X t ω)}
      ≤ μ {ω | δ ≤ edist (X (s i) ω) (X t ω) ^ p} := measure_mono hsubset
    _ ≤ (∫⁻ ω, edist (X (s i) ω) (X t ω) ^ p ∂μ) / δ :=
      meas_ge_le_lintegral_div hmeas hδne0 hδnetop
    _ ≤ ((C : ℝ≥0∞) * edist (s i) t ^ q) / δ :=
      ENNReal.div_le_div_right (h.kolmogorovCondition (s i) t) δ
    _ = ((C : ℝ≥0∞) / δ) * edist (s i) t ^ q := by
      simp only [div_eq_mul_inv, mul_right_comm]

variable (μ) in
/-- The finite-interval Kolmogorov condition requires positive exponents `α` and `β`
and the Kolmogorov condition on `[0, T]` with exponents `α` and `1 + β` and constant `C`. -/
def IsKolmogorovProcessOnIcc (X : NNReal → Ω → E) (T α β C : ℝ≥0) : Prop :=
  0 < α ∧
    0 < β ∧
      IsKolmogorovProcess (fun t : Set.Icc (0 : NNReal) T ↦ X t) μ (α : ℝ) (1 + (β : ℝ)) C

/-- The moment exponent `α` in the finite-interval Kolmogorov condition is positive. -/
theorem IsKolmogorovProcessOnIcc.alpha_pos
    {X : NNReal → Ω → E} {T α β C : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C) :
    0 < α := by
  rcases h with ⟨hα, -, -⟩
  exact hα

/-- The excess exponent `β` above one in the finite-interval Kolmogorov condition is positive. -/
theorem IsKolmogorovProcessOnIcc.beta_pos
    {X : NNReal → Ω → E} {T α β C : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C) :
    0 < β := by
  rcases h with ⟨-, hβ, -⟩
  exact hβ

/-- The finite-interval Kolmogorov condition gives the Kolmogorov condition for the
process restricted to `[0, T]` with exponents `α` and `1 + β`. -/
theorem IsKolmogorovProcessOnIcc.isKolmogorovProcess
    {X : NNReal → Ω → E} {T α β C : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C) :
    IsKolmogorovProcess (fun t : Set.Icc (0 : NNReal) T ↦ X t) μ (α : ℝ) (1 + (β : ℝ)) C := by
  rcases h with ⟨-, -, hX⟩
  exact hX

/-- Under the finite-interval Kolmogorov condition, the `α`-moment of an increment
between times in `[0, T]` is bounded by `C` times their distance to the power `1 + β`. -/
theorem IsKolmogorovProcessOnIcc.increment_lintegral_le
    {X : NNReal → Ω → E} {T α β C : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    {s t : NNReal} (hs : s ≤ T) (ht : t ≤ T) :
    ∫⁻ ω, edist (X t ω) (X s ω) ^ (α : ℝ) ∂μ ≤
      (C : ℝ≥0∞) * edist t s ^ (1 + (β : ℝ)) := by
  have hs' : s ∈ Set.Icc (0 : NNReal) T := by simpa using hs
  have ht' : t ∈ Set.Icc (0 : NNReal) T := by simpa using ht
  simpa [edist_comm] using h.isKolmogorovProcess.kolmogorovCondition ⟨s, hs'⟩ ⟨t, ht'⟩

end ProbabilityTheory
