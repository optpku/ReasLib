/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Branching
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.AEMeasurableSequence

/-!
# Offspring arrays for branching processes

The population recursion with one ancestor determines the branching process
pointwise. If measurable generations are realized by an independent
offspring array with a common law, the array admits a coordinatewise
measurable modification that preserves the recursion everywhere. The
modified array agrees with the original simultaneously at all coordinates
almost surely, and retains independence and the offspring law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

universe u

variable {Ω : Type u}

/-- A fallback offspring row with only the first coordinate nonzero
still sums to that first coordinate over any nonempty prefix. -/
private lemma sum_range_fallbackRow_eq {a : ℕ} :
    ∀ k : ℕ, Finset.sum (Finset.range (k + 1)) (fun i ↦ if i = 0 then a else 0) = a
  | 0 => by simp
  | k + 1 => by
      -- Proof comment: peel off the last term until only the `i = 0` contribution remains.
      rw [Finset.sum_range_succ, sum_range_fallbackRow_eq k]
      simp

/-- A population starting from one ancestor and satisfying the pointwise offspring recursion
agrees at every generation with the branching process built from that offspring array. -/
theorem eq_branchingProcess_of_recursion
    (Z : ℕ → Ω → ℕ) (offspring : ℕ → ℕ → Ω → ℕ)
    (hZ0 : ∀ ω, Z 0 ω = 1)
    (hrec : ∀ n ω, Z (n + 1) ω =
      Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω)) :
    ∀ n ω, Z n ω = branchingProcess 1 offspring n ω := by
  intro n
  induction n with
  | zero =>
      intro ω
      -- Both processes start from one ancestor.
      simpa [branchingProcess_zero] using hZ0 ω
  | succ n ih =>
      intro ω
      -- Rewrite the next generation using the common branching recursion.
      rw [hrec, branchingProcess]
      simp_rw [ih ω]

variable [MeasurableSpace Ω]

/-- An offspring array for measurable generations has a measurable modification that preserves
the pointwise recursion, joint independence, and all coordinate laws. The modification agrees
with the original array simultaneously at all coordinates almost everywhere. -/
theorem exists_measurable_offspring_modification
    (μ : Measure Ω) (Z : ℕ → Ω → ℕ) (p : PMF ℕ)
    {offspring : ℕ → ℕ → Ω → ℕ}
    (hZ_meas : ∀ n, Measurable (Z n))
    (hsucc : ∀ n ω, Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω))
    (hoffspring_indep : iIndepFun (fun ij : ℕ × ℕ ↦ offspring ij.1 ij.2) μ)
    (hoffspring_law : ∀ n i, HasLaw (offspring n i) p.toMeasure μ) :
    ∃ offspringMeas : ℕ → ℕ → Ω → ℕ,
      (∀ n i, Measurable (offspringMeas n i)) ∧
      (∀ n ω,
        Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspringMeas n i ω)) ∧
      iIndepFun (fun ij : ℕ × ℕ ↦ offspringMeas ij.1 ij.2) μ ∧
      (∀ n i, HasLaw (offspringMeas n i) p.toMeasure μ) ∧
      (∀ᵐ ω ∂μ, ∀ n i, offspringMeas n i ω = offspring n i ω) := by
  classical
  let offspringAe : ℕ × ℕ → Ω → ℕ := fun ij ω ↦ offspring ij.1 ij.2 ω
  let hf : ∀ ij : ℕ × ℕ, AEMeasurable (offspringAe ij) μ := by
    intro ij
    exact (hoffspring_law ij.1 ij.2).aemeasurable
  let offspringSeq : ℕ × ℕ → Ω → ℕ := aeSeq hf (fun _ _ ↦ True)
  let goodSet : Set Ω := aeSeqSet hf (fun _ _ ↦ True)
  let offspringMeas : ℕ → ℕ → Ω → ℕ :=
    fun n i ω ↦
      if hω : ω ∈ goodSet then offspringSeq (n, i) ω else if i = 0 then Z (n + 1) ω else 0
  have hgood_meas : MeasurableSet goodSet := aeSeq.aeSeqSet_measurableSet
  have hgood_ae : ∀ᵐ ω ∂μ, ω ∈ goodSet := by
    -- Proof comment: `aeSeq` repairs the whole offspring array simultaneously outside one null
    -- set, so a single good set controls every coordinate.
    exact ae_iff.2 <|
      aeSeq.measure_compl_aeSeqSet_eq_zero hf (Filter.Eventually.of_forall fun _ ↦ trivial)
  have hoffspringSeq_meas : ∀ n i, Measurable (fun ω ↦ offspringSeq (n, i) ω) := by
    intro n i
    simpa [offspringSeq] using aeSeq.measurable hf (fun _ _ ↦ True) (n, i)
  have hoffspringMeas_meas : ∀ n i, Measurable (offspringMeas n i) := by
    intro n i
    -- Proof comment: on the null complement we replace the row by the deterministic fallback
    -- row, and both branches remain measurable.
    refine Measurable.ite hgood_meas (hoffspringSeq_meas n i) ?_
    by_cases hi : i = 0
    · simpa [offspringMeas, hi] using hZ_meas (n + 1)
    · simp [hi]
  have hsucc_meas :
      ∀ n ω,
        Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspringMeas n i ω) := by
    intro n ω
    by_cases hω : ω ∈ goodSet
    · -- Proof comment: on the full-measure good set, the measurable repair agrees pointwise with
      -- the original offspring array.
      have hEq : ∀ i : ℕ, offspringMeas n i ω = offspring n i ω := by
        intro i
        simp [offspringMeas, hω, offspringSeq, offspringAe,
          aeSeq.aeSeq_eq_fun_of_mem_aeSeqSet hf hω (n, i)]
      calc
        Z (n + 1) ω = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspring n i ω) := hsucc n ω
        _ = Finset.sum (Finset.range (Z n ω)) (fun i ↦ offspringMeas n i ω) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact (hEq i).symm
    · -- Proof comment: off the good set, the fallback row stores the whole next generation in the
      -- first coordinate and zeros elsewhere, so the recursion is forced exactly.
      by_cases hZn : Z n ω = 0
      · have hnext_zero : Z (n + 1) ω = 0 := by
          simpa [hZn] using hsucc n ω
        simp [offspringMeas, hω, hZn, hnext_zero]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hZn
        simpa [offspringMeas, hω, hk] using
          (sum_range_fallbackRow_eq (a := Z (n + 1) ω) k).symm
  have hagree :
      ∀ᵐ ω ∂μ, ∀ n i, offspringMeas n i ω = offspring n i ω := by
    filter_upwards [hgood_ae] with ω hω n i
    simp [offspringMeas, hω, offspringSeq, offspringAe,
      aeSeq.aeSeq_eq_fun_of_mem_aeSeqSet hf hω (n, i)]
  have hoffspringMeas_indep :
      iIndepFun (fun ij : ℕ × ℕ ↦ offspringMeas ij.1 ij.2) μ := by
    refine hoffspring_indep.congr ?_
    intro ij
    filter_upwards [hagree] with ω hω
    exact (hω ij.1 ij.2).symm
  have hoffspringMeas_law : ∀ n i, HasLaw (offspringMeas n i) p.toMeasure μ := by
    intro n i
    refine (hoffspring_law n i).congr ?_
    filter_upwards [hagree] with ω hω
    exact hω n i
  exact ⟨offspringMeas, hoffspringMeas_meas, hsucc_meas, hoffspringMeas_indep,
    hoffspringMeas_law, hagree⟩

end ProbabilityTheory
