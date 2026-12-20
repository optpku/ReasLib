/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Reachability
public import ReasLib.Probability.Kernel.Singleton
public import ReasLib.Probability.Process.GreenFunction
public import ReasLib.Probability.Process.Markov.Realization

/-!
# Irreducibility, hitting probabilities, and Green functions

For a discrete-time Markov realization with measurable singletons,
positive probability of a visit after time zero is equivalent to
positive singleton transition mass at some positive time.
Irreducibility is characterized by positivity of the positive-time
Green function between distinct states. For realizations of kernel
powers, chain irreducibility agrees with kernel irreducibility for
counting measure and implies countability of the state space.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 17–19.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E] [MeasurableSingletonClass E]

/-- In a Markov-process realization, positive Green mass from `x` to `y` at cutoff `1`
implies positive singleton transition mass from `x` to `y` at some strictly positive time. -/
lemma existsPosStepMass_of_greenFunctionFrom_one_pos
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization κ P X] {x y : E}
    (hxy : 0 < greenFunctionFrom P X 1 x y) :
    ∃ n : ℕ, 0 < n ∧ 0 < (κ n) x ({y} : Set E) := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let hproc : IsStochasticProcess X := fun n ↦ hReal.measurable_process n
  -- In the nonnegative series for the Green function, some positive-time singleton event
  -- must have strictly positive mass.
  have hterm :
      ∃ n : ℕ, 0 < (P x : Measure Ω) {ω | 0 < n ∧ X n ω = y} := by
    by_contra hnot
    have hzero :
        ∑' n : ℕ, (P x : Measure Ω) {ω | 0 < n ∧ X n ω = y} = 0 := by
      rw [ENNReal.tsum_eq_zero]
      intro n
      exact le_antisymm (le_of_not_gt fun hn ↦ hnot ⟨n, hn⟩) bot_le
    rw [greenFunctionFrom_one_eq_tsum_positiveStateProbabilities P X hproc x y, hzero] at hxy
    exact lt_irrefl _ hxy
  rcases hterm with ⟨n, hn⟩
  have hnpos : 0 < n := by
    by_contra hnpos
    have hzeroEvent :
        (P x : Measure Ω) {ω | 0 < n ∧ X n ω = y} = 0 := by
      have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnpos
      subst hnzero
      simp
    exact hzeroEvent.not_gt hn
  have hstep :
      (P x : Measure Ω) {ω | 0 < n ∧ X n ω = y} = (κ n) x ({y} : Set E) := by
    have hpreimage : {ω | 0 < n ∧ X n ω = y} = X n ⁻¹' ({y} : Set E) := by
      ext ω
      simp [hnpos]
    rw [hpreimage]
    rw [← Measure.map_apply (hReal.measurable_process n) (MeasurableSet.singleton y)]
    rw [hReal.transition_eq x n]
  have hmass : 0 < (κ n) x ({y} : Set E) := by
    simpa [hstep] using hn
  exact ⟨n, hnpos, hmass⟩

/-- In a Markov-process realization, positive singleton transition mass from `x` to `y` at a
strictly positive time implies positive Green mass from `x` to `y` at cutoff `1`. -/
lemma greenFunctionFrom_one_pos_of_posStepMass
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization κ P X] {x y : E} {n : ℕ}
    (hn : 0 < n) (hstep : 0 < (κ n) x ({y} : Set E)) :
    0 < greenFunctionFrom P X 1 x y := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let hproc : IsStochasticProcess X := fun m ↦ hReal.measurable_process m
  -- Proof comment: the time-`n` singleton event is one nonzero summand in the Green-series
  -- expansion, so the whole series is positive.
  rw [greenFunctionFrom_one_eq_tsum_positiveStateProbabilities P X hproc x y]
  have hterm :
      0 < (P x : Measure Ω) {ω | 0 < n ∧ X n ω = y} := by
    have hpreimage : {ω | 0 < n ∧ X n ω = y} = X n ⁻¹' ({y} : Set E) := by
      ext ω
      simp [hn]
    rw [hpreimage]
    rw [← Measure.map_apply (hReal.measurable_process n) (MeasurableSet.singleton y)]
    rw [hReal.transition_eq x n]
    simpa using hstep
  exact lt_of_lt_of_le hterm
    (ENNReal.le_tsum (f := fun m : ℕ ↦ (P x : Measure Ω) {ω | 0 < m ∧ X m ω = y}) n)

/-- In a Markov-process realization, positive Green mass at cutoff `1` between all distinct
states implies positive Green mass for returns to each state. -/
private lemma selfGreenFunctionFrom_one_pos_of_offDiagonal
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization κ P X]
    (hoff : ∀ ⦃x y : E⦄, x ≠ y → 0 < greenFunctionFrom P X 1 x y) :
    ∀ x : E, 0 < greenFunctionFrom P X 1 x x := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  intro x
  by_cases hother : ∃ y : E, y ≠ x
  · obtain ⟨y, hyx⟩ := hother
    rcases existsPosStepMass_of_greenFunctionFrom_one_pos (κ := κ) P X (hoff hyx.symm) with
      ⟨n, hn, hxy⟩
    rcases existsPosStepMass_of_greenFunctionFrom_one_pos (κ := κ) P X (hoff hyx) with
      ⟨m, hm, hyxMass⟩
    have hreturn : 0 < (κ (n + m)) x ({x} : Set E) := by
      have hcomp :
          0 < ((κ m) ∘ₖ (κ n)) x ({x} : Set E) :=
        compSingletonMass_pos_of_posSingletonMass hxy hyxMass
      simpa [hReal.semigroup.comp_eq n m] using hcomp
    exact greenFunctionFrom_one_pos_of_posStepMass P X (add_pos hn hm) hreturn
  · -- Without a distinct state, the time-`1` singleton event is the whole path space.
    have hstep : 0 < (κ 1) x ({x} : Set E) := by
      rw [← hReal.transition_eq x 1]
      rw [Measure.map_apply (hReal.measurable_process 1) (MeasurableSet.singleton x)]
      have hpreimage : X 1 ⁻¹' ({x} : Set E) = Set.univ := by
        ext ω
        have heq : X 1 ω = x := by
          by_contra hne
          exact hother ⟨X 1 ω, hne⟩
        simp [heq]
      rw [hpreimage]
      simp
    have hone : 0 < (1 : ℕ) := by simp
    exact greenFunctionFrom_one_pos_of_posStepMass P X hone hstep

/-- For a Markov-process realization with measurable singletons, irreducibility is equivalent
to strict positivity of the Green function at cutoff `1` between every pair of distinct states. -/
theorem isIrreducibleMarkovChain_iff_greenFunctionFrom_one_pos_offDiagonal
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization κ P X] :
    IsIrreducibleMarkovChain P X ↔
      ∀ ⦃x y : E⦄, x ≠ y → 0 < greenFunctionFrom P X 1 x y := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let hproc : IsStochasticProcess X := fun n ↦ hReal.measurable_process n
  constructor
  · intro hirr x y hxy
    -- Transfer positive ever-hit probability to positive Green mass.
    exact (greenFunctionFrom_one_pos_iff_everHitsProbability_pos P X hproc x y).2 (hirr x y)
  · intro hgreen x y
    by_cases hxy : x = y
    · subst hxy
      have hdiag : 0 < greenFunctionFrom P X 1 x x :=
        selfGreenFunctionFrom_one_pos_of_offDiagonal (κ := κ) P X hgreen x
      -- Positive Green mass on the diagonal gives a positive return probability.
      exact (greenFunctionFrom_one_pos_iff_everHitsProbability_pos P X hproc x x).1 hdiag
    · -- Proof comment: the off-diagonal case is exactly the hypothesis `hgreen`.
      exact (greenFunctionFrom_one_pos_iff_everHitsProbability_pos P X hproc x y).1 (hgreen hxy)

/-- If an irreducible Markov chain realizes the powers of a kernel on a space with measurable
singletons, then the kernel is irreducible with respect to counting measure. -/
theorem IsIrreducibleMarkovChain.isCountIrreducible
    {κ : Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X]
    (hirr : IsIrreducibleMarkovChain P X) :
    Kernel.IsIrreducible (Measure.count : Measure E) κ := by
  constructor
  intro s _ hs x
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hs.ne'
  have hgreen : 0 < greenFunctionFrom P X 1 x y :=
    (greenFunctionFrom_one_pos_iff_everHitsProbability_pos P X
      (fun n ↦ hReal.measurable_process n) x y).2 (hirr x y)
  obtain ⟨n, _, hn⟩ :=
    existsPosStepMass_of_greenFunctionFrom_one_pos (κ := fun n ↦ κ ^ n) P X hgreen
  exact ⟨n, hn.trans_le (measure_mono (Set.singleton_subset_iff.mpr hy))⟩

/-- Every realization of the powers of a counting-measure irreducible kernel is an irreducible
Markov chain when the state space has measurable singletons. -/
theorem IsMarkovProcessRealization.isIrreducibleMarkovChain
    {κ : Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X]
    (hirr : Kernel.IsIrreducible (Measure.count : Measure E) κ) :
    IsIrreducibleMarkovChain P X := by
  refine (isIrreducibleMarkovChain_iff_greenFunctionFrom_one_pos_offDiagonal
    (κ := fun n : ℕ ↦ κ ^ n) P X).2 ?_
  intro x y hxy
  have hy : 0 < (Measure.count : Measure E) ({y} : Set E) := by simp
  obtain ⟨n, hn⟩ := hirr.irreducible (MeasurableSet.singleton y) hy x
  have hnpos : 0 < n := by
    by_contra hnpos
    have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnpos
    subst n
    change 0 < Kernel.id x ({y} : Set E) at hn
    simp [Kernel.id_apply, hxy] at hn
  exact greenFunctionFrom_one_pos_of_posStepMass P X hnpos hn

/-- An irreducible Markov chain that realizes the powers of a kernel on a space with measurable
singletons has countable state space. -/
theorem IsIrreducibleMarkovChain.countable
    {κ : Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X]
    (hirr : IsIrreducibleMarkovChain P X) : Countable E := by
  have hMarkov : IsMarkovKernel κ := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  exact @Kernel.countable_of_count_irreducible E _ _ κ hMarkov
    (hirr.isCountIrreducible (κ := κ))

/-- Positive probability of ever hitting `y` from `x` after time zero yields a strictly
positive time at which the transition kernel from `x` assigns positive mass to `{y}`. -/
theorem existsPosStepMass_of_everHitsProbability_pos
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization κ P X] {x y : E}
    (hxy : 0 < everHitsProbability P X x y) :
    ∃ n : ℕ, 0 < n ∧ 0 < (κ n) x ({y} : Set E) := by
  exact existsPosStepMass_of_greenFunctionFrom_one_pos P X
    ((greenFunctionFrom_one_pos_iff_everHitsProbability_pos
      P X hReal.measurable_process x y).2 hxy)

/-- Positive singleton transition mass at a strictly positive time gives positive
probability of ever hitting the destination after time zero. -/
theorem everHitsProbability_pos_of_positiveStepMass
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization κ P X] {x y : E} {n : ℕ}
    (hn : 0 < n) (hmass : 0 < (κ n) x ({y} : Set E)) :
    0 < everHitsProbability P X x y :=
  (greenFunctionFrom_one_pos_iff_everHitsProbability_pos P X hReal.measurable_process x y).1
    (greenFunctionFrom_one_pos_of_posStepMass P X hn hmass)

end ProbabilityTheory
