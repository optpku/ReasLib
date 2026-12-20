/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Process.EntranceTime
public import ReasLib.Probability.Process.Markov.Realization
public import ReasLib.Probability.Process.Markov.EntranceLaw

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Count

/-!
# Recurrence and return times of Markov chains

Recurrence means that the chain returns to its starting state almost
surely at a strictly positive time. Positive recurrence requires a
finite expected first return time, and null recurrence describes
recurrent states with infinite expected return time. Transience of a
state means that its return probability is strictly less than one.

For a Markov realization, recurrence is equivalent to divergence of
the diagonal Green function and implies almost-sure finiteness of every
successive return time. The Green function is finite at a transient
target, and the expected first return time is the sum of its tail
probabilities.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 17 and 19.
-/

public section

open MeasureTheory Filter
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v}

/-- The expected first strictly positive return time `𝔼_x[τ_x^1]` under the starting law
`P x`, taken in the extended nonnegative reals. -/
@[expose]
def expectedFirstReturnTime (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x : E) : ℝ≥0∞ :=
  ∫⁻ ω, (iteratedEntranceTime X x 1 ω : ℝ≥0∞) ∂(P x : Measure Ω)

/-- A state `x` is recurrent if its strictly positive-time return probability `F(x,x)` is `1`. -/
@[expose]
def IsRecurrentState (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x : E) : Prop :=
  everHitsProbability P X x x = 1

section

variable [MeasurableSpace E] [MeasurableSingletonClass E]
variable {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [realization : IsMarkovProcessRealization κ P X]

private theorem return_inter_history_mass (x : E) {A : Set Ω} {j k : ℕ}
    (hA : MeasurableSet[generatedFiltrationSpace X j] A)
    (hAt : A ⊆ X j ⁻¹' {x}) :
    (P x : Measure Ω) (A ∩ X (k + j) ⁻¹' {x}) = κ k x {x} * (P x : Measure Ω) A := by
  let μ : Measure Ω := P x
  let B : Set Ω := X (k + j) ⁻¹' {x}
  have hB : MeasurableSet B := realization.measurable_process _ (measurableSet_singleton x)
  have hHistory := generatedFiltrationSpace_le_ambient X realization.measurable_process j
  have hAmbient : MeasurableSet A := hHistory A hA
  have hMarkov : μ⟦B | generatedFiltrationSpace X j⟧ =ᵐ[μ]
      fun ω ↦ (κ k (X j ω)).real {x} :=
    realization.markov_property x (measurableSet_singleton x) j k
  have hκ : κ k x {x} ≠ ⊤ := by
    rw [← realization.transition_eq x k]
    exact measure_ne_top _ _
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top hκ (measure_ne_top _ _))).mp ?_
  rw [ENNReal.toReal_mul]
  change μ.real (A ∩ B) = (κ k x).real {x} * μ.real A
  calc
    μ.real (A ∩ B) = ∫ ω in A, (μ⟦B | generatedFiltrationSpace X j⟧) ω ∂μ := by
      rw [setIntegral_condExp hHistory ((integrable_const (1 : ℝ)).indicator hB) hA,
        ← integral_indicator hAmbient]
      symm
      simpa [Set.indicator_indicator, Set.inter_comm, smul_eq_mul] using
        integral_indicator_const (μ := μ) (1 : ℝ) (hAmbient.inter hB)
    _ = ∫ ω in A, (κ k (X j ω)).real {x} ∂μ := integral_congr_ae hMarkov.restrict
    _ = ∫ _ in A, (κ k x).real {x} ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [self_mem_ae_restrict (μ := μ) hAmbient] with ω hω
      have heq : X j ω = x := by simpa using hAt hω
      rw [heq]
    _ = (κ k x).real {x} * μ.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- In a discrete-time Markov realization, a state with infinite total diagonal transition mass
is recurrent: the process started there returns at a strictly positive time with probability one. -/
theorem isRecurrentState_of_tsum_kernel_self_eq_top
    (κ : ℕ → Kernel E E) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [h : IsMarkovProcessRealization κ P X] (x : E)
    (hInfinite : (∑' n, κ n x {x}) = ⊤) : IsRecurrentState P X x := by
  classical
  let μ : Measure Ω := P x
  let V (n : ℕ) : Set Ω := X n ⁻¹' {x}
  let A (j : ℕ) : Set Ω := V (j + 1) \ ⋃ i : Fin j, V (i.val + 1)
  let p (n : ℕ) := μ (V n)
  let q := μ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x}
  have hMarginal (n : ℕ) : p n = κ n x {x} := by
    rw [← h.transition_eq x n, Measure.map_apply (h.measurable_process n) (measurableSet_singleton x)]
  have hZero : p 0 = 1 := by
    rw [hMarginal, ← h.transition_eq x 0, h.initial_eq]
    simp
  have hHistory (j n : ℕ) (hn : n ≤ j + 1) :
      MeasurableSet[generatedFiltrationSpace X (j + 1)] (V n) := by
    refine (Measurable.of_comap_le ?_) (measurableSet_singleton x)
    exact le_iSup₂_of_le n hn le_rfl
  have hA (j : ℕ) : MeasurableSet[generatedFiltrationSpace X (j + 1)] (A j) :=
    (hHistory j (j + 1) le_rfl).diff
      (MeasurableSet.iUnion fun i : Fin j ↦ hHistory j (i.val + 1) (by omega))
  have hDisjoint : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    have ordered {i j : ℕ} (hij : i < j) : Disjoint (A i) (A j) := by
      refine Set.disjoint_left.2 fun ω hi hj => hj.2 ?_
      exact Set.mem_iUnion.2 ⟨⟨i, hij⟩, hi.1⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ordered hlt
    · exact (ordered hgt).symm
  have hFirstTotal : (∑' j, μ (A j)) ≤ q := by
    rw [← measure_iUnion hDisjoint (fun j ↦
      (generatedFiltrationSpace_le_ambient X h.measurable_process (j + 1)) _ (hA j))]
    refine measure_mono ?_
    intro ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω
    exact ⟨j + 1, Nat.succ_pos _, hj.1⟩
  -- Every visit at a positive time lies in a slice indexed by its first positive return.
  have hVisit (N n : ℕ) (hn : n < N) :
      p (n + 1) ≤ ∑ j ∈ Finset.range N, if j ≤ n then μ (A j) * p (n - j) else 0 := by
    let S (j : ℕ) := if j ≤ n then A j ∩ V (n + 1) else ∅
    have hCover : V (n + 1) ⊆ ⋃ j ∈ Finset.range N, S j := by
      intro ω hω
      have hex : ∃ i : ℕ, ω ∈ V (i + 1) := ⟨n, hω⟩
      have hle := Nat.find_min' hex hω
      refine Set.mem_iUnion.2 ⟨Nat.find hex, Set.mem_iUnion.2
        ⟨Finset.mem_range.2 (hle.trans_lt hn), ?_⟩⟩
      rw [show S (Nat.find hex) = A (Nat.find hex) ∩ V (n + 1) from ite_eq_left hle]
      refine ⟨⟨Nat.find_spec hex, ?_⟩, hω⟩
      intro hw
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
      exact Nat.find_min hex i.isLt hi
    refine ((measure_mono hCover).trans (measure_biUnion_finset_le _ _)).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ≤ n
    · have htime : (n - j) + (j + 1) = n + 1 := by omega
      rw [ite_eq_left hj, show S j = A j ∩ V (n + 1) from ite_eq_left hj, hMarginal, mul_comm]
      simpa only [V, htime] using
        (return_inter_history_mass (κ := κ) (P := P) (X := X) x
          (k := n - j) (hA j) (fun _ hw ↦ hw.1))
    · simp [S, hj]
  let U (N : ℕ) := ∑ n ∈ Finset.range N, p n
  have hSum (N : ℕ) : U (N + 1) ≤ 1 + q * U N := by
    rw [show U (N + 1) = 1 + ∑ n ∈ Finset.range N, p (n + 1) by
      change (∑ n ∈ Finset.range (N + 1), p n) = _
      rw [Finset.sum_range_succ', hZero, add_comm]]
    apply add_le_add_right
    calc
      (∑ n ∈ Finset.range N, p (n + 1)) ≤
          ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range N,
            if j ≤ n then μ (A j) * p (n - j) else 0 :=
        Finset.sum_le_sum fun n hn ↦ hVisit N n (Finset.mem_range.1 hn)
      _ ≤ ∑ j ∈ Finset.range N, μ (A j) * U N := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        apply mul_le_mul_right
        have hreindex :
            (∑ n ∈ (Finset.range N).filter (fun n ↦ j ≤ n), p (n - j)) =
              ∑ n ∈ Finset.range (N - j), p n := by
          refine Finset.sum_bij (fun n _ ↦ n - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_range] at hn
            exact Finset.mem_range.2 (by omega)
          · intro a ha b hb hab
            simp only [Finset.mem_filter, Finset.mem_range] at ha hb
            omega
          · intro n hn
            rw [Finset.mem_range] at hn
            exact ⟨n + j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
        rw [hreindex]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le _ _)) (fun _ _ _ ↦ zero_le)
      _ ≤ q * U N := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_left ((ENNReal.sum_le_tsum _).trans hFirstTotal) _
  by_contra hNot
  have hq : q < 1 := by
    refine lt_of_le_of_ne (show q ≤ 1 from prob_le_one) ?_
    intro heq
    apply hNot
    rw [IsRecurrentState, everHitsProbability_def]
    change q.toReal = 1
    simp [heq]
  let C : ℝ≥0∞ := (1 - q)⁻¹
  have hPositive : 1 - q ≠ 0 := ne_of_gt (tsub_pos_of_lt hq)
  have hFinite : C ≠ ⊤ := ENNReal.inv_ne_top.mpr hPositive
  have hCancel : (1 - q) * C = 1 :=
    ENNReal.mul_inv_cancel hPositive (ne_top_of_le_ne_top (by simp) tsub_le_self)
  have hFixed : 1 + q * C = C := by
    calc
      1 + q * C = (1 - q) * C + q * C := by rw [hCancel]
      _ = C := by rw [← add_mul, tsub_add_cancel_of_le hq.le, one_mul]
  have hBound : ∀ N, U N ≤ C := by
    intro N
    induction N with
    | zero => simp [U]
    | succ N ih => exact (hSum N).trans ((add_le_add_right (mul_le_mul_right ih q) 1).trans_eq hFixed)
  have hAll : (∑' n, p n) ≤ C := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hBound
  simp only [hMarginal, hInfinite] at hAll
  exact hFinite (top_unique hAll)

end

/-- A state `x` is positive recurrent if the expected first return time `𝔼_x[τ_x^1]` is finite. -/
@[expose]
def IsPositiveRecurrentState
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x : E) : Prop :=
  expectedFirstReturnTime P X x < ⊤

/-- A state `x` is null recurrent if it is recurrent and its expected first return time is infinite. -/
@[expose]
def IsNullRecurrentState
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x : E) : Prop :=
  IsRecurrentState P X x ∧ ¬ IsPositiveRecurrentState P X x

/-- A state `x` is transient if its strictly positive-time return probability `F(x,x)` is
strictly smaller than `1`. -/
@[expose]
def IsTransientState (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x : E) : Prop :=
  everHitsProbability P X x x < 1

/-- A state `x` is absorbing for the one-step transition matrix `p` if it stays at `x` with
probability `1` in one step. -/
@[expose]
def IsAbsorbingState (p : E → E → ℝ≥0∞) (x : E) : Prop :=
  p x x = 1

/-- A Markov chain is recurrent if every state is recurrent. -/
@[expose]
def IsRecurrentMarkovChain (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ x : E, IsRecurrentState P X x

/-- A Markov chain is positive recurrent if every state is positive recurrent. -/
@[expose]
def IsPositiveRecurrentMarkovChain
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ x : E, IsPositiveRecurrentState P X x

/-- A Markov chain is null recurrent if every state is null recurrent. -/
@[expose]
def IsNullRecurrentMarkovChain
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ x : E, IsNullRecurrentState P X x

/-- A discrete-time chain is transient if every recurrent state under the starting laws `P`
and path `X` is absorbing for the specified one-step transition matrix `p`. -/
@[expose]
def IsTransientMarkovChain
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ x : E, IsRecurrentState P X x → IsAbsorbingState p x

/-- If every state of a realization of the powers of the matrix kernel of `p` is transient,
then every recurrent state is absorbing for `p`, since there are no recurrent states. -/
theorem isTransientMarkovChain_of_forall_isTransientState
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n) P X]
    (htransient : ∀ x : E, IsTransientState P X x) :
    IsTransientMarkovChain p P X := by
  intro x hx
  have hx_not_transient : ¬ IsTransientState P X x := by
    rw [IsTransientState, hx]
    simp
  exact False.elim (hx_not_transient (htransient x))

/-- Every nonabsorbing state of a transient chain has strictly positive-time return
probability less than one. -/
theorem isTransientState_of_nonabsorbing
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (htransient : IsTransientMarkovChain p P X) {a : E}
    (ha : ¬ IsAbsorbingState p a) :
    IsTransientState P X a := by
  have hle : everHitsProbability P X a a ≤ 1 := by
    rw [everHitsProbability_def]
    exact measureReal_le_one
  exact lt_of_le_of_ne hle (fun hrec ↦ ha (htransient a hrec))

section GreenColumn

variable [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The full Green function splits into the time-zero Dirac mass at the target and the
strictly positive-time Green function. -/
theorem greenFunction_eq_dirac_add_greenFunctionFrom_one
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [hReal : IsMarkovProcessRealization κ P X] (x a : E) :
    greenFunction P X x a = Measure.dirac x {a} + greenFunctionFrom P X 1 x a := by
  have hzero : (P x : Measure Ω) {ω | X 0 ω = a} = Measure.dirac x {a} := by
    change (P x : Measure Ω) (X 0 ⁻¹' {a}) = Measure.dirac x ({a} : Set E)
    rw [← hReal.initial_eq x, Measure.map_apply (hReal.measurable_process 0)
      (measurableSet_singleton a)]
  have htail : greenFunctionFrom P X 1 x a =
      ∑' n : ℕ, (P x : Measure Ω) {ω | X (n + 1) ω = a} := by
    rw [greenFunctionFrom_one_eq_tsum_positiveStateProbabilities P X
      hReal.measurable_process x a, tsum_eq_zero_add' ENNReal.summable]
    simp
  rw [greenFunction_eq_tsum_stateProbabilities P X hReal.measurable_process x a,
    tsum_eq_zero_add' ENNReal.summable, hzero, htail]

/-- Expected visits to `a` after time zero form a geometric series whose leading factor is
the positive-time hit probability from `x` and whose ratio is the return probability at `a`. -/
theorem greenFunctionFrom_one_eq_tsum_everHits_mul_selfPowers
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [hReal : IsMarkovProcessRealization κ P X] (x a : E) :
    greenFunctionFrom P X 1 x a =
      ∑' n : ℕ, ENNReal.ofReal (everHitsProbability P X x a * everHitsProbability P X a a ^ n) := by
  rw [greenFunctionFrom_one_eq_tsum_iteratedEntranceMasses P X hReal.measurable_process x a]
  calc
    _ = ∑' k : ℕ+, ENNReal.ofReal
          (everHitsProbability P X x a * everHitsProbability P X a a ^ k.natPred) := by
      refine tsum_congr fun k ↦ ?_
      rw [← probReal_iteratedEntranceTime_lt_top (κ := κ) (P := P) (X := X) x a k,
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = _ := by
      simpa using Equiv.tsum_eq Equiv.pnatEquivNat (fun n : ℕ ↦
        ENNReal.ofReal (everHitsProbability P X x a * everHitsProbability P X a a ^ n))

/-- The positive-time Green function of a transient target is finite from every starting state. -/
theorem greenFunctionFrom_one_lt_top_of_isTransientState
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization κ P X] {a : E} (ha : IsTransientState P X a) (x : E) :
    greenFunctionFrom P X 1 x a < ⊤ := by
  have hnonneg : 0 ≤ everHitsProbability P X a a := measureReal_nonneg
  have hle : everHitsProbability P X x a ≤ 1 := by
    rw [everHitsProbability_def]
    exact measureReal_le_one
  rw [greenFunctionFrom_one_eq_tsum_everHits_mul_selfPowers (κ := κ) P X x a]
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (everHitsProbability P X a a) ^ n := by
      refine ENNReal.tsum_le_tsum fun n ↦ ?_
      rw [← ENNReal.ofReal_pow hnonneg]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (pow_nonneg hnonneg _) hle)
    _ < ⊤ := _root_.tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr ha)

/-- For a transient target, the full Green function is finite from every starting state,
including the contribution of the initial visit. -/
theorem greenFunction_lt_top_of_isTransientState
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization κ P X] {a : E} (ha : IsTransientState P X a) (x : E) :
    greenFunction P X x a < ⊤ := by
  rw [greenFunction_eq_dirac_add_greenFunctionFrom_one (κ := κ) P X x a]
  exact ENNReal.add_lt_top.mpr
    ⟨measure_lt_top _ _, greenFunctionFrom_one_lt_top_of_isTransientState (κ := κ) P X ha x⟩

end GreenColumn

section DiagonalGreen

variable [MeasurableSpace E] [MeasurableSingletonClass E]
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}

/-- On the diagonal, the iterated-entrance probability series equals the shifted power series of `F(x, x)`. -/
private lemma iteratedEntranceProbabilitySeries_eq_selfPowerSeries
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] (x : E) :
    (∑' k : ℕ+, ENNReal.ofReal ((P x : Measure Ω).real {ω | (iteratedEntranceTime X x k) ω < ⊤})) =
      ∑' n : ℕ, ENNReal.ofReal ((everHitsProbability P X x x) ^ (n + 1)) := by
  -- Proof comment: replace each iterated-entrance probability by the finite-entrance probability formula, then
  -- reindex the `ℕ+`-series along `Equiv.pnatEquivNat`.
  calc
    (∑' k : ℕ+, ENNReal.ofReal ((P x : Measure Ω).real {ω | (iteratedEntranceTime X x k) ω < ⊤})) =
        ∑' k : ℕ+, ENNReal.ofReal (everHitsProbability P X x x * everHitsProbability P X x x ^ k.natPred) := by
          refine tsum_congr fun k ↦ ?_
          simpa using congrArg ENNReal.ofReal
            (probReal_iteratedEntranceTime_lt_top
              (κ := κ) (P := P) (X := X) x x k)
    _ = ∑' n : ℕ, ENNReal.ofReal (everHitsProbability P X x x * everHitsProbability P X x x ^ n) := by
          simpa using
            (Equiv.tsum_eq Equiv.pnatEquivNat
              (fun n : ℕ ↦ ENNReal.ofReal (everHitsProbability P X x x * everHitsProbability P X x x ^ n)))
    _ = ∑' n : ℕ, ENNReal.ofReal ((everHitsProbability P X x x) ^ (n + 1)) := by
          refine tsum_congr fun n ↦ ?_
          rw [pow_succ, mul_comm]

/-- The positive-time diagonal Green function is the shifted geometric
series of successive return probabilities. -/
private lemma greenFunctionFromOneSelf_eq_tsum_selfPowers
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] (x : E) :
    greenFunctionFrom P X 1 x x =
      ∑' n : ℕ, ENNReal.ofReal ((everHitsProbability P X x x) ^ (n + 1)) := by
  -- Proof comment: rewrite the positive-time Green function as the iterated-entrance series, then
  -- reindex that series along `ℕ+ ≃ ℕ`.
  rw [greenFunctionFrom_one_eq_tsum_iteratedEntranceMasses P X
    (IsMarkovProcessRealization.measurable_process (κ := κ) (P := P) (X := X)) x x]
  refine Eq.trans (tsum_congr fun k ↦ ?_)
    (iteratedEntranceProbabilitySeries_eq_selfPowerSeries (P := P) (X := X) (κ := κ) x)
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The full diagonal Green function splits into the deterministic
time-`0` visit and the strictly positive-time diagonal Green tail. -/
private lemma greenFunctionSelf_eq_one_add_greenFunctionFromOneSelf
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] (x : E) :
    greenFunction P X x x = 1 + greenFunctionFrom P X 1 x x := by
  simpa using greenFunction_eq_dirac_add_greenFunctionFrom_one (κ := κ) P X x x

/-- A shifted geometric series of `ℝ≥0∞`-casts is finite whenever the
ratio lies in `[0, 1)`. -/
private lemma ennrealOfRealTsumGeometricSucc_lt_top {q : ℝ}
    (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1) :
    ∑' n : ℕ, ENNReal.ofReal (q ^ (n + 1)) < ⊤ := by
  have hsum : Summable (fun n : ℕ ↦ q ^ (n + 1)) :=
    (_root_.summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq_nonneg hq_lt_one)
  -- Proof comment: summability in `ℝ` keeps the pointwise `ℝ≥0∞` casts finite because all terms
  -- are nonnegative.
  calc
    ∑' n : ℕ, ENNReal.ofReal (q ^ (n + 1))
      = ENNReal.ofReal (∑' n : ℕ, q ^ (n + 1)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg]
          · intro n
            exact pow_nonneg hq_nonneg _
          · exact hsum
    _ < ⊤ := by
          simp

/-- An infinite diagonal Green value forces recurrence. -/
lemma isRecurrentState_of_greenFunctionSelf_eq_top
    {κ : ℕ → Kernel E E} [hReal : IsMarkovProcessRealization κ P X]
    (x : E) (hx : greenFunction P X x x = ⊤) :
    IsRecurrentState P X x := by
  apply isRecurrentState_of_tsum_kernel_self_eq_top κ P X x
  rw [greenFunction_eq_tsum_stateProbabilities P X hReal.measurable_process x x] at hx
  have hseries :
      (∑' n, κ n x {x}) = ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = x} := by
    refine tsum_congr fun n ↦ ?_
    change κ n x {x} = (P x : Measure Ω) (X n ⁻¹' {x})
    rw [← hReal.transition_eq x n,
      Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton x)]
  exact hseries.trans hx

/-- Recurrence forces the diagonal Green value to be infinite. -/
lemma greenFunctionSelf_eq_top_of_isRecurrentState
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) (hx : IsRecurrentState P X x) :
    greenFunction P X x x = ⊤ := by
  have htail :
      greenFunctionFrom P X 1 x x = ∑' n : ℕ, (1 : ℝ≥0∞) := by
    -- Proof comment: recurrence makes every return-probability power equal to `1`, so the
    -- positive-time Green tail is the divergent series of ones.
    calc
      greenFunctionFrom P X 1 x x = ∑' n : ℕ, ENNReal.ofReal ((everHitsProbability P X x x) ^ (n + 1)) := by
        rw [greenFunctionFromOneSelf_eq_tsum_selfPowers (P := P) (X := X) (κ := κ)]
      _ = ∑' n : ℕ, ENNReal.ofReal (1 ^ (n + 1 : ℕ)) := by
            refine tsum_congr fun n ↦ ?_
            rw [IsRecurrentState] at hx
            simp [hx]
      _ = ∑' n : ℕ, (1 : ℝ≥0∞) := by
            refine tsum_congr fun n ↦ ?_
            simp
  -- Proof comment: add the deterministic time-`0` visit to the already divergent positive-time
  -- tail.
  calc
    greenFunction P X x x = 1 + greenFunctionFrom P X 1 x x := by
      rw [greenFunctionSelf_eq_one_add_greenFunctionFromOneSelf (P := P) (X := X) (κ := κ)]
    _ = 1 + ∑' n : ℕ, (1 : ℝ≥0∞) := by
          rw [htail]
    _ = ⊤ := by
          simp

end DiagonalGreen

/-- Starting at a recurrent state, almost surely every iterated return time is finite. -/
lemma recurrentState_ae_allIteratedEntranceTimes_finite
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [hReal : IsMarkovProcessRealization κ P X] (x : E) (hx : IsRecurrentState P X x) :
    ∀ᵐ ω ∂(P x : Measure Ω), ∀ k : ℕ+, (iteratedEntranceTime X x k) ω < ⊤ := by
  have hrec : everHitsProbability P X x x = 1 := by
    simpa [IsRecurrentState] using hx
  -- Combine the probability-one finite-entrance events over all positive indices.
  refine ae_all_iff.2 fun k ↦ ?_
  have hfinite_meas :
      MeasurableSet {ω | (iteratedEntranceTime X x k) ω < ⊤} :=
    iteratedEntranceTimeFiniteEvent_measurable (κ := κ) (P := P) (X := X) x k
  change {ω | (iteratedEntranceTime X x k) ω < ⊤} ∈ ae (P x : Measure Ω)
  refine (mem_ae_iff_prob_eq_one hfinite_meas).2 ?_
  rw [← ENNReal.toReal_eq_one_iff]
  calc
    (P x : Measure Ω).real {ω | (iteratedEntranceTime X x k) ω < ⊤}
      = everHitsProbability P X x x * everHitsProbability P X x x ^ k.natPred := by
          simpa using
            (probReal_iteratedEntranceTime_lt_top
              (κ := κ) (P := P) (X := X) x x k)
    _ = 1 := by
          simp [hrec]

section

variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}

/-- The first return time is at least one, so its expectation is
nonzero. -/
lemma one_le_expectedFirstReturnTime (x : E) :
    (1 : ℝ≥0∞) ≤ expectedFirstReturnTime P X x := by
  -- Proof comment: the first positive entrance time starts at time `1`, so it dominates the
  -- constant function `1` pointwise and therefore also after integration.
  have hpointwise : ∀ ω : Ω, (1 : ℝ≥0∞) ≤ (iteratedEntranceTime X x 1 ω : ℝ≥0∞) := by
    intro ω
    exact_mod_cast
      (show (1 : ℕ∞) ≤ iteratedEntranceTime X x 1 ω by
        have h : (1 : ℕ∞) ≤ hittingAfter X ({x} : Set E) 1 ω := le_hittingAfter
          (u := X) (s := ({x} : Set E)) (n := 1) ω
        simpa only [iteratedEntranceTime_one] using! h)
  calc
    (1 : ℝ≥0∞) = ∫⁻ _ω, (1 : ℝ≥0∞) ∂(P x : Measure Ω) := by simp
    _ ≤ ∫⁻ ω, (iteratedEntranceTime X x 1 ω : ℝ≥0∞) ∂(P x : Measure Ω) := by
      exact lintegral_mono hpointwise
    _ = expectedFirstReturnTime P X x := by
      rfl

omit [MeasurableSpace Ω] in
/-- The event `{ω | iteratedEntranceTime X x 1 ω ≤ n}` is exactly the occurrence of
`x` at some time between `1` and `n`. -/
lemma firstReturnTime_le_iff
    (x : E) (n : ℕ) (ω : Ω) :
    iteratedEntranceTime X x 1 ω ≤ n ↔ ∃ j ∈ Set.Icc 1 n, X j ω = x := by
  -- Proof comment: specialize the bounded-hitting-time characterization of `hittingAfter` to the
  -- singleton set `{x}` and rewrite the membership condition.
  have h :
      MeasureTheory.hittingAfter X ({x} : Set E) 1 ω ≤ n ↔
        ∃ j ∈ Set.Icc 1 n, X j ω ∈ ({x} : Set E) :=
    hittingAfter_le_iff
  simpa [iteratedEntranceTime_one, Set.mem_singleton_iff] using! h

/-- The counting measure of the initial segment below `t : ℕ∞`
recovers `t` itself. -/
private lemma count_lt_enat_eq (t : ℕ∞) :
    Measure.count {n : ℕ | (n : ℕ∞) < t} = t := by
  -- Proof comment: split into the infinite case and the finite case identified by `ENat.toNat`.
  by_cases ht : t = ⊤
  · subst ht
    simp [Measure.count_univ]
  · have hEq :
        {n : ℕ | (n : ℕ∞) < t} = (Finset.range (ENat.toNat t) : Set ℕ) := by
          have hco : (ENat.toNat t : ℕ∞) = t := (ENat.natCast_toNat_eq_self).2 ht
          ext n
          rw [← hco]
          simp
    rw [hEq, Measure.count_apply_finset]
    have hco : (ENat.toNat t : ℕ∞) = t := (ENat.natCast_toNat_eq_self).2 ht
    rw [Finset.card_range]
    exact congrArg (fun s : ℕ∞ ↦ (s : ℝ≥0∞)) hco

omit [MeasurableSpace Ω] in
/-- The pointwise tail-indicator series is the counting measure of the
tail set `{n | n < τ_x^1(ω)}`. -/
private lemma tsum_tailIndicators_eq_countTailMass
    {X : ℕ → Ω → E} (x : E) (ω : Ω) :
    (∑' n : ℕ,
      Set.indicator {ω' | (n : ℕ∞) < iteratedEntranceTime X x 1 ω'} (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      Measure.count {n : ℕ | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  -- Proof comment: rewrite the sum over `ℕ` as the sum over the subtype of admissible indices.
  classical
  rw [Measure.count_apply MeasurableSet.of_discrete]
  calc
    ∑' n : ℕ,
        Set.indicator {ω' | (n : ℕ∞) < iteratedEntranceTime X x 1 ω'} (fun _ ↦ (1 : ℝ≥0∞)) ω
      = ∑' _ : {n : ℕ | (n : ℕ∞) < iteratedEntranceTime X x 1 ω}, (1 : ℝ≥0∞) := by
          simpa [Set.indicator_apply] using
            (tsum_subtype {n : ℕ | (n : ℕ∞) < iteratedEntranceTime X x 1 ω}
              (fun _ : ℕ ↦ (1 : ℝ≥0∞))).symm
    _ = ENat.card {n : ℕ | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
          simpa using
            (ENNReal.tsum_one :
              ∑' _ : {n : ℕ | (n : ℕ∞) < iteratedEntranceTime X x 1 ω}, (1 : ℝ≥0∞) =
                ENat.card {n : ℕ | (n : ℕ∞) < iteratedEntranceTime X x 1 ω})
    _ = ({n : ℕ | (n : ℕ∞) < iteratedEntranceTime X x 1 ω}).encard := by
          rw [ENat.card_coe_set_eq]

omit [MeasurableSpace Ω] in
/-- The first return time equals the tail-indicator series of the
events `{ω | n < τ_[X, x]^1 ω}`. -/
private lemma firstReturnTime_eq_tsum_tailIndicators
    {X : ℕ → Ω → E} (x : E) (ω : Ω) :
    (iteratedEntranceTime X x 1 ω : ℝ≥0∞) =
      ∑' n : ℕ,
        Set.indicator {ω' | (n : ℕ∞) < iteratedEntranceTime X x 1 ω'} (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  -- Proof comment: rewrite the series as a counting measure of the tail set and identify it with
  -- the `ℕ∞`-valued first return time.
  calc
    (iteratedEntranceTime X x 1 ω : ℝ≥0∞)
      = Measure.count {n : ℕ | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
          symm
          exact count_lt_enat_eq (iteratedEntranceTime X x 1 ω)
    _ = ∑' n : ℕ,
          Set.indicator
            {ω' | (n : ℕ∞) < iteratedEntranceTime X x 1 ω'} (fun _ ↦ (1 : ℝ≥0∞)) ω := by
          symm
          exact tsum_tailIndicators_eq_countTailMass (X := X) x ω

end

section

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}

/-- The positive-time return event
`{ω | iteratedEntranceTime X x 1 ω < ⊤}` is measurable. -/
lemma measurableSet_firstReturnTimeFinite
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization κ P X] (x : E) :
    MeasurableSet {ω | iteratedEntranceTime X x 1 ω < ⊤} := by
  -- Proof comment: finiteness of the first return time means the path hits `x` at some time
  -- `n + 1`, so the event is a countable union of measurable singleton fibers.
  have hEq :
      {ω | iteratedEntranceTime X x 1 ω < ⊤} = ⋃ n : ℕ, X n.succ ⁻¹' ({x} : Set E) := by
    ext ω
    constructor
    · intro hω
      rcases (hittingAfter_singleton_lt_top_iff X x ω).1 (by
        simpa only [Set.mem_ofPred_eq, iteratedEntranceTime_one] using! hω) with ⟨n, hn, hnx⟩
      rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
      exact Set.mem_iUnion.2 ⟨m, by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hnx⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
      have hhit := (hittingAfter_singleton_lt_top_iff X x ω).2
        ⟨n.succ, Nat.succ_pos _, by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hn⟩
      simpa only [Set.mem_ofPred_eq, iteratedEntranceTime_one] using! hhit
  rw [hEq]
  refine MeasurableSet.iUnion ?_
  intro n
  exact
    (IsMarkovProcessRealization.measurable_process (κ := κ) (P := P) (X := X) n.succ)
      (measurableSet_singleton x)

/-- Finite expected first return time forces recurrence. -/
lemma positiveRecurrentState_isRecurrentState
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) (hx : IsPositiveRecurrentState P X x) :
    IsRecurrentState P X x := by
  -- Proof comment: if the complement of the finite-return event had positive mass, the first
  -- return time would dominate an `∞`-valued indicator on a positive-measure set, contradicting
  -- finiteness of the expectation.
  classical
  let A : Set Ω := {ω | iteratedEntranceTime X x 1 ω < ⊤}
  have hA_meas : MeasurableSet A :=
    measurableSet_firstReturnTimeFinite (κ := κ) (P := P) (X := X) x
  have hAc_zero : (P x : Measure Ω) Aᶜ = 0 := by
    by_contra hAc_zero
    have hindicator_top :
        ∫⁻ ω,
          Set.indicator Aᶜ (fun _ ↦ (∞ : ℝ≥0∞)) ω ∂(P x : Measure Ω) = ∞ := by
      have hmeas :
          AEMeasurable (Set.indicator Aᶜ (fun _ ↦ (∞ : ℝ≥0∞))) (P x : Measure Ω) :=
        (measurable_const.indicator hA_meas.compl).aemeasurable
      have hset :
          (P x : Measure Ω)
            {ω | Set.indicator Aᶜ (fun _ ↦ (∞ : ℝ≥0∞)) ω = ∞} ≠ 0 := by
        have hEq :
            {ω | Set.indicator Aᶜ (fun _ ↦ (∞ : ℝ≥0∞)) ω = ∞} = Aᶜ := by
          ext ω
          by_cases hω : ω ∈ Aᶜ
          · have hnotA : ω ∉ A := hω
            simp [Set.indicator, hω, hnotA]
          · have hA : ω ∈ A := by simpa using hω
            simp [Set.indicator, hω, hA]
        rw [hEq]
        exact hAc_zero
      exact lintegral_eq_top_of_measure_eq_top_ne_zero hmeas hset
    have hdom :
        ∫⁻ ω, Set.indicator Aᶜ (fun _ ↦ (∞ : ℝ≥0∞)) ω ∂(P x : Measure Ω) ≤
          expectedFirstReturnTime P X x := by
      rw [expectedFirstReturnTime]
      refine lintegral_mono fun ω ↦ ?_
      by_cases hω : ω ∈ Aᶜ
      · have hτ : iteratedEntranceTime X x 1 ω = ⊤ := by
          simpa [A, Set.mem_ofPred_eq, lt_top_iff_ne_top] using hω
        simp [Set.indicator, hω, hτ]
      · simp [Set.indicator, hω]
    have htop : expectedFirstReturnTime P X x = ∞ := by
      exact top_le_iff.mp (hindicator_top ▸ hdom)
    exact (ne_of_lt hx) htop
  have hA_prob : (P x : Measure Ω) A = 1 := by
    have hA_le : (P x : Measure Ω) A ≤ 1 := by
      have hA_le_univ : (P x : Measure Ω) A ≤ (P x : Measure Ω) Set.univ :=
        measure_mono (show A ⊆ Set.univ by intro ω _; simp)
      simpa using hA_le_univ
    have hA_ge : 1 ≤ (P x : Measure Ω) A := by
      have hunion : A ∪ Aᶜ = Set.univ := by
        exact Set.union_compl_self A
      calc
        1 = (P x : Measure Ω) Set.univ := by simp
        _ ≤ (P x : Measure Ω) A + (P x : Measure Ω) Aᶜ := by
              have hUnion_le :
                  (P x : Measure Ω) (A ∪ Aᶜ) ≤ (P x : Measure Ω) A + (P x : Measure Ω) Aᶜ :=
                measure_union_le A Aᶜ
              simpa [hunion] using hUnion_le
        _ = (P x : Measure Ω) A := by rw [hAc_zero, add_zero]
    exact le_antisymm hA_le hA_ge
  have hhit :
      (P x : Measure Ω) {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = 1 := by
    have hEq : {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = A := by
      ext ω
      simpa only [A, Set.mem_ofPred_eq, iteratedEntranceTime_one] using!
        (hittingAfter_singleton_lt_top_iff X x ω).symm
    rw [hEq]
    exact hA_prob
  -- Proof comment: the recurrent-state predicate is exactly the probability-one version of the
  -- same positive-time return event.
  rw [IsRecurrentState, everHitsProbability_def, Measure.real_def]
  exact (ENNReal.toReal_eq_one_iff _).2 hhit

/-- The event `{ω | iteratedEntranceTime X x 1 ω ≤ n}` is measurable. -/
lemma measurableSet_firstReturnTimeLe
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization κ P X] (x : E) (n : ℕ) :
    MeasurableSet {ω | iteratedEntranceTime X x 1 ω ≤ n} := by
  -- Proof comment: rewrite the bounded return-time event as a finite union of singleton fibers
  -- of the coordinates `X j`.
  have hEq :
      {ω | iteratedEntranceTime X x 1 ω ≤ n} =
        ⋃ j ∈ ((Finset.Icc 1 n : Finset ℕ) : Set ℕ), X j ⁻¹' ({x} : Set E) := by
    ext ω
    simp [firstReturnTime_le_iff]
  rw [hEq]
  refine MeasurableSet.biUnion (Set.to_countable _) ?_
  intro j hj
  exact
    (IsMarkovProcessRealization.measurable_process (κ := κ) (P := P) (X := X) j)
      (MeasurableSet.singleton x)

/-- The tail event `{ω | n < τ_x^1(ω)}` is measurable. -/
lemma measurableSet_firstReturnTimeTail
    {κ : ℕ → Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization κ P X] (x : E) (n : ℕ) :
    MeasurableSet {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  -- Proof comment: the strict tail is the complement of the measurable bounded-horizon event.
  have hEq :
      {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} = {ω | iteratedEntranceTime X x 1 ω ≤ n}ᶜ := by
    ext ω
    simp
  rw [hEq]
  exact (measurableSet_firstReturnTimeLe (κ := κ) (P := P) (X := X) x n).compl

/-- `𝔼_x[τ_x^1]` is the tail-probability series of the first return
time. -/
lemma expectedFirstReturnTime_eq_tsum_tailProbabilities
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) :
    expectedFirstReturnTime P X x =
      ∑' n : ℕ, (P x : Measure Ω) {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
  -- Proof comment: rewrite the integrand pointwise as the tail-indicator series, commute the
  -- countable sum through the integral, and evaluate each indicator integral as a tail
  -- probability.
  rw [expectedFirstReturnTime]
  calc
    ∫⁻ ω, (iteratedEntranceTime X x 1 ω : ℝ≥0∞) ∂(P x : Measure Ω)
      = ∫⁻ ω,
          ∑' n : ℕ,
            Set.indicator {ω' | (n : ℕ∞) < iteratedEntranceTime X x 1 ω'} (fun _ ↦ (1 : ℝ≥0∞)) ω
          ∂(P x : Measure Ω) := by
            refine lintegral_congr_ae ?_
            filter_upwards [] with ω
            rw [firstReturnTime_eq_tsum_tailIndicators (X := X) x ω]
    _ = ∑' n : ℕ,
          ∫⁻ ω,
            Set.indicator {ω' | (n : ℕ∞) < iteratedEntranceTime X x 1 ω'} (fun _ ↦ (1 : ℝ≥0∞)) ω
          ∂(P x : Measure Ω) := by
            have hIndicator_meas :
                ∀ n : ℕ,
                  AEMeasurable
                    (fun ω ↦
                      Set.indicator
                        {ω' | (n : ℕ∞) < iteratedEntranceTime X x 1 ω'}
                        (fun _ ↦ (1 : ℝ≥0∞)) ω)
                    (P x : Measure Ω) := by
              intro n
              have hmeas :
                  Measurable
                    (Set.indicator
                      {ω' | (n : ℕ∞) < iteratedEntranceTime X x 1 ω'}
                      (fun _ ↦ (1 : ℝ≥0∞))) :=
                measurable_const.indicator
                  (measurableSet_firstReturnTimeTail (κ := κ) (P := P) (X := X) x n)
              exact hmeas.aemeasurable
            rw [lintegral_tsum hIndicator_meas]
    _ = ∑' n : ℕ, (P x : Measure Ω) {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω} := by
          refine tsum_congr fun n ↦ ?_
          exact
            (lintegral_indicator_one (μ := (P x : Measure Ω))
              (s := {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω})
              (measurableSet_firstReturnTimeTail (κ := κ) (P := P) (X := X) x n))

end

end ProbabilityTheory
