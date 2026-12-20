/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import ReasLib.MeasureTheory.MeasurableSpace.Tail
import Mathlib.Probability.Independence.ZeroOne

/-!
# Conditional expectation on zero–one σ-algebras

If every event in a sub-σ-algebra has probability zero or one, conditioning
on that σ-algebra gives the ordinary expectation almost everywhere. By
Kolmogorov's zero–one law, this applies to the expectation of the first
variable in a measurable independent sequence given its tail σ-algebra.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 8 and 12.
-/

public section

open Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace MeasureTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

variable [IsProbabilityMeasure P]

/-- Under a probability measure, if every event in a sub-σ-algebra `ℱ` has probability zero
or one, the conditional expectation of an ambient-measurable real function on `ℱ` equals its
expectation almost everywhere. -/
theorem condExp_zero_one_subalgebra_ae_eq {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {X : Ω → ℝ}
    (hX_meas : Measurable[mΩ] X)
    (h_zero_one : ∀ A : Set Ω, MeasurableSet[ℱ] A → P A = 0 ∨ P A = 1) :
    P[X | ℱ] =ᵐ[P] fun _ ↦ P[X] := by
  -- First show that `ℱ` is independent of every ambient measurable event by the zero-one rule.
  have h_indep_full : Indep ℱ mΩ P := by
    rw [indep_iff_forall_indepSet]
    intro s t hs ht
    refine (indepSet_iff_measure_inter_eq_mul (hℱ _ hs) ht P).2 ?_
    rcases h_zero_one s hs with hs_zero | hs_one
    · rw [hs_zero, zero_mul]
      exact measure_mono_null Set.inter_subset_left hs_zero
    · have hs_compl_zero : P sᶜ = 0 := by
        have hs_compl_eq : P sᶜ = 1 - P s := by
          exact prob_compl_eq_one_sub (hℱ _ hs)
        simpa [hs_one] using hs_compl_eq
      calc
        P (s ∩ t) = P t := by
          rw [Set.inter_comm]
          exact measure_inter_conull hs_compl_zero
        _ = P s * P t := by rw [hs_one, one_mul]
  -- Then restrict the second σ-algebra to `σ(X)` and apply the independence theorem
  -- for conditional expectation.
  have h_indep_X : Indep (MeasurableSpace.comap X (borel ℝ)) ℱ P :=
    (indep_of_indep_of_le_right h_indep_full hX_meas.comap_le).symm
  simpa using
    condExp_indep_eq hX_meas.comap_le hℱ (comap_measurable X).stronglyMeasurable h_indep_X

/-- For a measurable independent real sequence on a probability space, the conditional
expectation of `X 0` given the tail σ-algebra equals its expectation almost surely. -/
theorem condExp_first_tail_ae_eq_expectation_of_iIndepFun
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ) :
    μ[X 0 | tailRandomVariableMeasurableSpace X] =ᵐ[μ] fun _ ↦ μ[X 0] := by
  let ℱ : ℕ → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap (X n) (borel ℝ)
  have h_tail_eq : tailRandomVariableMeasurableSpace X = limsup ℱ atTop := by
    change limsup ℱ cofinite = limsup ℱ atTop
    rw [Nat.cofinite_eq_atTop]
  have h_tail_le : tailRandomVariableMeasurableSpace X ≤ mΩ := by
    rw [h_tail_eq]
    exact limsup_le_iSup.trans (iSup_le fun n ↦ (hX_meas n).comap_le)
  refine condExp_zero_one_subalgebra_ae_eq h_tail_le (hX_meas 0) ?_
  intro A hA
  have hA_tail : MeasurableSet[limsup ℱ atTop] A := by
    rw [← h_tail_eq]
    exact hA
  exact measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun n ↦ (hX_meas n).comap_le) hX_indep.iIndep hA_tail

end MeasureTheory
