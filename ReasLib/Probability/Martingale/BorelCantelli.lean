/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.BorelCantelli

/-!
# Conditional Borel–Cantelli

For events measurable at their respective times, the sum of their conditional
probabilities given the preceding filtration levels diverges almost surely exactly
where infinitely many events occur. On a finite measure space this is also stated
as a null symmetric difference between the divergence event and the event limsup.
The event at time zero can be arbitrary.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

public section

open Filter
open scoped BigOperators ProbabilityTheory symmDiff

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {A : ℕ → Set Ω}

/-- For a finite measure `μ`, if each `A (n + 1)` is measurable at time `n + 1`, then the real
partial sums of `μ⟦A (n + 1) | ℱ n⟧` tend to `+∞` precisely on `limsup A atTop`, almost everywhere.
The initial event `A 0` is arbitrary. -/
theorem ae_tendsto_condProb_sum_iff_mem_limsup
    (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A (n + 1))) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ ∑ k ∈ Finset.range n, (μ⟦A (k + 1) | ℱ k⟧) ω)
      atTop atTop ↔ ω ∈ limsup A atTop := by
  let s : ℕ → Set Ω
    | 0 => ∅
    | n + 1 => A (n + 1)
  have hs : ∀ n, MeasurableSet[ℱ n] (s n) := by
    intro n
    cases n with
    | zero =>
        simp [s]
    | succ n =>
        simpa [s] using hA n
  have hs_shift : (fun n ↦ s (n + 1)) = fun n ↦ A (n + 1) := by
    funext n
    simp [s]
  have hlimsup : limsup s atTop = limsup A atTop := by
    rw [← limsup_nat_add s 1, ← limsup_nat_add A 1, hs_shift]
  have hOne : (1 : Ω → ℝ) = (fun _ ↦ 1) := rfl
  filter_upwards [ae_mem_limsup_atTop_iff μ hs] with ω hω
  simpa [hlimsup, s, hOne] using hω.symm

/-- For a finite measure `μ` and events `A (n + 1)` measurable at time `n + 1`, the event where
the real partial sums of `μ⟦A (n + 1) | ℱ n⟧` tend to `+∞` and the event `limsup A atTop` have
symmetric difference of measure zero. -/
theorem measure_symmDiff_condProb_sum_limsup_eq_zero
    (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A (n + 1))) :
    μ
      ({ω | Tendsto
          (fun n ↦ ∑ k ∈ Finset.range n, (μ⟦A (k + 1) | ℱ k⟧) ω)
          atTop atTop} ∆
        limsup A atTop) = 0 := by
  exact measure_symmDiff_eq_zero_iff.mpr <|
    eventuallyEqSet_iff.2 (ae_tendsto_condProb_sum_iff_mem_limsup hA)

end MeasureTheory
