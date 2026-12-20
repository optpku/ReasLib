/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Period
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Kernel.Irreducible
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Reachability for discrete Markov kernels

Counting-measure irreducibility gives a positive singleton transition in some
number of steps between any two states. For a Markov kernel with measurable
singletons, this also forces the state space to be countable. Positive
multistep transitions can be split at an intermediate state, so inclusion
of the positive one-step transitions of two kernels extends to all powers.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]

/-- For a kernel irreducible with respect to counting measure, every state is reachable
from every starting state at some natural-number time with positive singleton mass. -/
theorem exists_mem_positiveTransitionStepSet
    (κ : Kernel E E) [Kernel.IsIrreducible (Measure.count : Measure E) κ]
    (x y : E) : ∃ n : ℕ, n ∈ positiveTransitionStepSet κ x y := by
  have hy : (Measure.count : Measure E) {y} > 0 := by simp
  obtain ⟨n, hn⟩ := Kernel.IsIrreducible.irreducible (φ := Measure.count) (κ := κ)
    (measurableSet_singleton y) hy x
  exact ⟨n, (mem_positiveTransitionStepSet_iff κ x y n).2 hn⟩

namespace Kernel

/-- A Markov kernel irreducible with respect to counting measure on a space with measurable
singletons has countable state space. The states reached at each time from a fixed state have
positive singleton mass in a probability measure, and their union covers the state space. -/
theorem countable_of_count_irreducible
    (κ : Kernel E E) [IsMarkovKernel κ] [IsIrreducible (Measure.count : Measure E) κ] :
    Countable E := by
  rcases isEmpty_or_nonempty E with hempty | hnonempty
  · exact ⟨⟨fun _ ↦ 0, fun x _ _ ↦ (hempty.false x).elim⟩⟩
  obtain ⟨x₀⟩ := hnonempty
  let reachable : ℕ → Set E := fun n ↦ {y | n ∈ positiveTransitionStepSet κ x₀ y}
  have hmass (n : ℕ) : (κ ^ n) x₀ Set.univ = 1 := by
    induction n with
    | zero =>
        rw [pow_zero]
        change Kernel.id x₀ Set.univ = 1
        simp [Kernel.id_apply]
    | succ n ihn =>
        rw [pow_succ_apply_eq_lintegral κ n x₀ MeasurableSet.univ]
        simp [ihn]
  have hcount (n : ℕ) : (reachable n).Countable := by
    change Set.Countable {y : E | n ∈ positiveTransitionStepSet κ x₀ y}
    simp only [mem_positiveTransitionStepSet_iff]
    -- The disjoint measurable singletons have finite total mass in the n-step law.
    exact Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top ((κ ^ n) x₀)
      (fun y : E ↦ measurableSet_singleton y)
      (fun _ _ h ↦ Set.disjoint_singleton.2 h)
      (ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt
        (by rw [hmass n]; exact ENNReal.one_lt_top)))
  have hcover : (⋃ n, reachable n) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨n, hn⟩ := exists_mem_positiveTransitionStepSet κ x₀ y
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  apply Set.countable_univ_iff.1
  rw [← hcover]
  exact Set.countable_iUnion hcount

/-- On a countable space with measurable singletons, a positive `(n + 1)`-step transition
to a singleton admits an intermediate state reached with positive mass in `n` steps and
from which the last step has positive singleton mass. -/
theorem exists_pos_pow_succ_midpoint [Countable E]
    {κ : Kernel E E} {n : ℕ} {x z : E}
    (hxz : 0 < (κ ^ (n + 1)) x ({z} : Set E)) :
    ∃ y : E, 0 < (κ ^ n) x ({y} : Set E) ∧ 0 < κ y ({z} : Set E) := by
  rw [pow_succ_apply_eq_lintegral κ n x (measurableSet_singleton z),
    lintegral_countable'] at hxz
  by_contra hmid
  apply hxz.ne'
  refine ENNReal.tsum_eq_zero.2 fun y ↦ ?_
  by_contra hterm
  obtain ⟨hyz, hxy⟩ := ENNReal.mul_pos_iff.1 (pos_iff_ne_zero.2 hterm)
  exact hmid ⟨y, hxy, hyz⟩

omit [MeasurableSingletonClass E] in
/-- If every positive one-step singleton transition of `κ` is positive for `η`, the
same inclusion holds for all natural powers on a countable discrete measurable space. -/
theorem pos_pow_singleton_of_pos_singleton [DiscreteMeasurableSpace E] [Countable E]
    (κ η : Kernel E E)
    (hstep : ∀ ⦃x y : E⦄, 0 < κ x ({y} : Set E) → 0 < η x ({y} : Set E)) :
    ∀ ⦃n : ℕ⦄ ⦃x y : E⦄, 0 < (κ ^ n) x ({y} : Set E) → 0 < (η ^ n) x ({y} : Set E) := by
  intro n x y hxy
  induction n generalizing x y with
  | zero =>
      -- At time zero both kernels are the identity kernel.
      simpa [pow_zero] using hxy
  | succ n ih =>
      -- Transfer the two parts of the path through the intermediate state and compose them.
      obtain ⟨z, hxz, hzy⟩ := exists_pos_pow_succ_midpoint (κ := κ) hxy
      have hxz' : n ∈ positiveTransitionStepSet η x z :=
        (mem_positiveTransitionStepSet_iff η x z n).2 (ih hxz)
      have hzy' : 1 ∈ positiveTransitionStepSet η z y :=
        (mem_positiveTransitionStepSet_iff η z y 1).2 (by simpa [pow_one] using hstep hzy)
      exact (mem_positiveTransitionStepSet_iff η x y (n + 1)).1
        (positiveTransitionStepSet_add_mem hxz' hzy')

end Kernel

end ProbabilityTheory
