/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.Reset
public import ReasLib.Probability.Process.Markov.Recurrence
public import ReasLib.Probability.Process.Markov.Restart
import ReasLib.Probability.Kernel.InvariantDistributions
import ReasLib.Probability.Process.Markov.Communication
import ReasLib.Probability.Process.Markov.Irreducibility
import ReasLib.Probability.Process.Markov.ReturnCycle

/-!
# Recurrence of the reset walk

The probability that the first positive return to zero takes more than
`n` steps is the product of the first `n` upward probabilities. Summing
these tails gives the extended expected first return time.

When every upward probability `p n` is positive, the chain is recurrent
exactly when the series of reset probabilities `1 - p n` diverges. It is
positive recurrent exactly when the prefix-product series is finite.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

noncomputable section

universe u

namespace ProbabilityTheory

section ResetWalkRealization

variable {Ω : Type u} [MeasurableSpace Ω]
variable {p : ResetWalkParameters} {P : ℕ → ProbabilityMeasure Ω} {X : ℕ → Ω → ℕ}
variable [IsMarkovProcessRealization (fun n : ℕ ↦ resetWalkKernel p ^ n) P X]

/-- If every `p_n` is positive, then starting from `0` the realized
reset walk hits any nonzero target state `x` with positive probability. -/
lemma resetWalk_everHitsProbabilityPosFromZero
    (hp : ∀ n : ℕ, 0 < p n) {x : ℕ} (hx : x ≠ 0) :
    0 < everHitsProbability P X 0 x := by
  let hReal : IsMarkovProcessRealization (fun n : ℕ ↦ resetWalkKernel p ^ n) P X := inferInstance
  let hproc : IsStochasticProcess X := fun n ↦ hReal.measurable_process n
  have hxpos : 0 < x := Nat.pos_iff_ne_zero.mpr hx
  have hstep :
      0 < ((resetWalkKernel p ^ x) 0) ({x} : Set ℕ) := by
    rw [resetWalkKernelPow_apply_zero_singleton]
    rw [resetWalkPrefixProductENNReal_eq_ofReal]
    exact ENNReal.ofReal_pos.mpr (resetWalkPrefixProduct_pos p hp x)
  have hgreen : 0 < greenFunctionFrom P X 1 0 x :=
    greenFunctionFrom_one_pos_of_posStepMass P X hxpos hstep
  exact (greenFunctionFrom_one_pos_iff_everHitsProbability_pos P X hproc 0 x).1 hgreen

/-- The one-step state slice has exactly the mass prescribed by the
reset-walk transition matrix. -/
lemma resetWalkTimeOne_stateEvent
    (x y : ℕ) :
    (P x : Measure Ω) {ω | X 1 ω = y} = resetWalkTransitionMatrix p x y := by
  let hReal : IsMarkovProcessRealization (fun k : ℕ ↦ resetWalkKernel p ^ k) P X := inferInstance
  have hTransition :
      ((P x : Measure Ω).map (X 1)) ({y} : Set ℕ) =
        ((resetWalkKernel p ^ 1) x) ({y} : Set ℕ) :=
    congrArg (fun μ : Measure ℕ ↦ μ ({y} : Set ℕ)) (hReal.transition_eq x 1)
  have hKernel :
      resetWalkKernel p x ({y} : Set ℕ) = resetWalkTransitionMatrix p x y := by
    rw [resetWalkKernel, discreteMatrixKernel_apply_singleton]
  rw [pow_one, hKernel] at hTransition
  -- Proof comment: the time-one marginal is exactly the one-step kernel row.
  simpa [Measure.map_apply, hReal.measurable_process 1] using! hTransition

/-- A zero-based no-hit horizon is exactly the tail event of the first
positive return time to `0`. -/
lemma resetWalkNoHitHorizon_zero_eq_firstReturnTail
    (n : ℕ) :
    noHitHorizon X 0 0 n = {ω | (n : ℕ∞) < iteratedEntranceTime X 0 1 ω} := by
  -- Proof comment: avoiding `0` at times `1, …, n` is exactly the statement that the first
  -- positive return time to `0` is strictly larger than `n`.
  ext ω
  constructor
  · intro hω
    change (n : ℕ∞) < iteratedEntranceTime X 0 1 ω
    by_contra hle
    have hle' : iteratedEntranceTime X 0 1 ω ≤ n := le_of_not_gt hle
    rcases (firstReturnTime_le_iff (X := X) 0 n ω).1 hle' with ⟨j, hj, hjEq⟩
    exact hω j hj.1 hj.2 (by simpa [zero_add] using hjEq)
  · intro hω
    intro m hm hmN hmEq
    have hle : iteratedEntranceTime X 0 1 ω ≤ n :=
      (firstReturnTime_le_iff (X := X) 0 n ω).2
        ⟨m, ⟨hm, hmN⟩, by simpa [zero_add] using hmEq⟩
    exact not_lt_of_ge hle hω

/-- After one successful jump to `s + 1`, the remaining no-hit horizon
factors through the restarted law from `s + 1`. -/
lemma resetWalkNoHitAfterSuccessor_eq_mul
    {p : ResetWalkParameters} {P : ℕ → ProbabilityMeasure Ω} {X : ℕ → Ω → ℕ}
    [IsMarkovProcessRealization (fun k : ℕ ↦ resetWalkKernel p ^ k) P X]
    (s M : ℕ) :
    (P s : Measure Ω) ({ω | X 1 ω = s + 1} ∩ noHitHorizon X 0 1 M) =
      (P (s + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
        (P s : Measure Ω) {ω | X 1 ω = s + 1} := by
  have hA_meas : MeasurableSet[generatedFiltrationSpace X 1] {ω | X 1 ω = s + 1} := by
    have hX1 : Measurable[generatedFiltrationSpace X 1] (X 1) := by
      refine Measurable.of_comap_le ?_
      exact le_iSup_of_le 1 <| le_iSup_of_le le_rfl le_rfl
    simpa [Set.preimage] using hX1 (MeasurableSet.singleton (s + 1))
  have hA_sub : {ω | X 1 ω = s + 1} ⊆ {ω | X 1 ω = s + 1} := by
    intro ω hω
    exact hω
  -- Proof comment: this is the target-zero specialization of the finite no-hit factorization.
  exact measure_inter_prefix_noHitHorizon_eq_mul
    (κ := fun k : ℕ ↦ resetWalkKernel p ^ k) (P := P) (X := X)
    (z := 0) (x := s) (y := s + 1) (A := {ω | X 1 ω = s + 1})
    (n := 1) (M := M) hA_meas hA_sub

/-- Finite no-hit horizons split according to the state visited at
time `1`. -/
private theorem resetWalkNoHitHorizon_stepDecomposition
    {p : ResetWalkParameters} {P : ℕ → ProbabilityMeasure Ω} {X : ℕ → Ω → ℕ}
    [IsMarkovProcessRealization (fun k : ℕ ↦ resetWalkKernel p ^ k) P X]
    (start M : ℕ) :
    (P start : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
      ∑' z : ℕ,
        (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
          (P start : Measure Ω) {ω | X 1 ω = z + 1} := by
  let A : ℕ → Set Ω := fun z ↦ {ω | X 1 ω = z + 1}
  have hsplit :
      noHitHorizon X 0 0 (M + 1) =
        ⋃ z : ℕ, A z ∩ noHitHorizon X 0 1 M := by
    ext ω
    constructor
    · intro hω
      have hstep_ne_zero : X 1 ω ≠ 0 := by
        exact hω 1 (by simp) (by omega)
      rcases Nat.exists_eq_succ_of_ne_zero hstep_ne_zero with ⟨z, hz⟩
      refine Set.mem_iUnion.2 ⟨z, ?_⟩
      refine ⟨by simpa [A, hz], ?_⟩
      intro m hm hmM
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hω (m + 1) (by omega) (by omega)
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨z, hωz⟩
      rcases hωz with ⟨hz, htail⟩
      intro m hm hmM
      cases m with
      | zero =>
          omega
      | succ m =>
          cases m with
          | zero =>
              have hstep_ne_zero : X 1 ω ≠ 0 := by
                rw [hz]
                omega
              simpa using hstep_ne_zero
          | succ k =>
              have htail' : X (1 + (k + 1)) ω ≠ 0 := htail (k + 1) (by simp) (by omega)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.succ_eq_add_one] using
                htail'
  have hpairwise :
      Pairwise (fun z w : ℕ ↦ Disjoint (A z ∩ noHitHorizon X 0 1 M)
        (A w ∩ noHitHorizon X 0 1 M)) := by
    intro z w hzw
    refine Set.disjoint_left.2 ?_
    intro ω hωz hωw
    have : z + 1 = w + 1 := hωz.1.symm.trans hωw.1
    exact hzw (Nat.succ.inj this)
  have hmeas :
      ∀ z : ℕ, MeasurableSet (A z ∩ noHitHorizon X 0 1 M) := by
    intro z
    let hReal : IsMarkovProcessRealization (fun k : ℕ ↦ resetWalkKernel p ^ k) P X := inferInstance
    exact
      (hReal.measurable_process 1 (measurableSet_singleton (z + 1))).inter
        (measurableSet_noHitHorizon
          (κ := fun k : ℕ ↦ resetWalkKernel p ^ k) (P := P) (X := X) 0 1 M)
  have hslices :
      ∀ z : ℕ,
        (P start : Measure Ω) (A z ∩ noHitHorizon X 0 1 M) =
          (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
            (P start : Measure Ω) (A z) := by
    intro z
    have hA_meas : MeasurableSet[generatedFiltrationSpace X 1] (A z) := by
      have hX1 : Measurable[generatedFiltrationSpace X 1] (X 1) := by
        refine Measurable.of_comap_le ?_
        exact le_iSup_of_le 1 <| le_iSup_of_le le_rfl le_rfl
      simpa [A, Set.preimage] using hX1 (MeasurableSet.singleton (z + 1))
    have hA_sub : A z ⊆ {ω | X 1 ω = z + 1} := by
      intro ω hω
      exact hω
    exact measure_inter_prefix_noHitHorizon_eq_mul
      (κ := fun k : ℕ ↦ resetWalkKernel p ^ k) (P := P) (X := X)
      (z := 0) (x := start) (y := z + 1) (A := A z)
      (n := 1) (M := M) hA_meas hA_sub
  calc
    (P start : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
        (P start : Measure Ω) (⋃ z : ℕ, A z ∩ noHitHorizon X 0 1 M) := by
          rw [hsplit]
    _ = ∑' z : ℕ, (P start : Measure Ω) (A z ∩ noHitHorizon X 0 1 M) := by
          rw [measure_iUnion hpairwise]
          exact hmeas
    _ = ∑' z : ℕ,
          (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
            (P start : Measure Ω) (A z) := by
              refine tsum_congr fun z ↦ hslices z

/-- The finite no-hit horizon started from `s` is exactly the shifted
prefix product `∏_{k < n} p (s + k)`. -/
lemma resetWalkNoHitHorizon_eq_shiftedPrefixProduct
    (s n : ℕ) :
    (P s : Measure Ω) (noHitHorizon X 0 0 n) =
      ENNReal.ofReal (Finset.prod (Finset.range n) fun k ↦ p (s + k)) := by
  induction n generalizing s with
  | zero =>
      have hset : noHitHorizon X 0 0 0 = Set.univ := by
        ext ω
        constructor
        · intro _
          simp
        · intro _
          intro m hm1 hm0 hmEq
          omega
      -- Proof comment: a horizon of length `0` imposes no constraint, so the probability is `1`.
      simp [hset]
  | succ n ih =>
      have hdecomp :
          (P s : Measure Ω) (noHitHorizon X 0 0 (n + 1)) =
            ∑' z : ℕ,
              (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 n) *
                (P s : Measure Ω) {ω | X 1 ω = z + 1} := by
        exact resetWalkNoHitHorizon_stepDecomposition (p := p) (P := P) (X := X) s n
      calc
        (P s : Measure Ω) (noHitHorizon X 0 0 (n + 1)) =
            ∑' z : ℕ,
              (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 n) *
                (P s : Measure Ω) {ω | X 1 ω = z + 1} := hdecomp
        _ = ∑' z : ℕ,
              ENNReal.ofReal (Finset.prod (Finset.range n) fun k ↦ p (z + 1 + k)) *
                (P s : Measure Ω) {ω | X 1 ω = z + 1} := by
                refine tsum_congr fun z ↦ ?_
                rw [ih (z + 1)]
        _ = ENNReal.ofReal (Finset.prod (Finset.range n) fun k ↦ p (s + 1 + k)) *
              (P s : Measure Ω) {ω | X 1 ω = s + 1} := by
                refine tsum_eq_single s ?_
                intro z hz
                have hz_zero : (P s : Measure Ω) {ω | X 1 ω = z + 1} = 0 := by
                  have hsz : s ≠ z := by simpa [eq_comm] using hz
                  rw [resetWalkTimeOne_stateEvent (p := p) (P := P) (X := X) (x := s) (y := z + 1)]
                  rw [resetWalkTransitionMatrix_apply_succ (p := p) (n := z) (y := s)]
                  simp [hsz]
                simp [hz_zero]
        _ =
            ENNReal.ofReal (Finset.prod (Finset.range n) fun k ↦ p (s + 1 + k)) *
              ENNReal.ofReal (p s) := by
                rw [resetWalkTimeOne_stateEvent (p := p) (P := P) (X := X) (x := s) (y := s + 1)]
                rw [resetWalkTransitionMatrix_apply_succ (p := p) (n := s) (y := s)]
                simp
        _ =
            ENNReal.ofReal
              ((Finset.prod (Finset.range n) fun k ↦ p (s + 1 + k)) * p s) := by
              rw [ENNReal.ofReal_mul]
              exact Finset.prod_nonneg fun k hk ↦ (p.property (s + 1 + k)).1
        _ = ENNReal.ofReal (Finset.prod (Finset.range (n + 1)) fun k ↦ p (s + k)) := by
              congr 1
              rw [Finset.prod_range_succ' (f := fun k ↦ p (s + k))]
              simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The first-return tail probabilities at state `0` are exactly the
explicit prefix products of the reset-walk parameters. -/
lemma resetWalkFirstReturnTail_zero_eq_prefixProduct
    (n : ℕ) :
    (P 0 : Measure Ω) {ω | (n : ℕ∞) < iteratedEntranceTime X 0 1 ω} =
      resetWalkPrefixProductENNReal p n := by
      -- Proof comment: rewrite the tail event as the corresponding zero-based no-hit horizon and
      -- then specialize the shifted-product formula at `s = 0`.
  rw [← resetWalkNoHitHorizon_zero_eq_firstReturnTail (X := X) (n := n)]
  rw [resetWalkNoHitHorizon_eq_shiftedPrefixProduct (p := p) (P := P) (X := X) (s := 0) (n := n)]
  rw [resetWalkPrefixProductENNReal_eq_ofReal, resetWalkPrefixProduct]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k hk
  simp

/-- The extended expected first return time to zero of a realized reset walk equals
the sum of its prefix products, starting with the empty product at time zero. -/
theorem expectedFirstReturnTime_resetWalk_zero_eq_massSeries :
    expectedFirstReturnTime P X 0 = resetWalkMassSeries p := by
  -- Proof comment: identify the expected first return time with the tail-probability series and
  -- then rewrite each tail term by the explicit reset-walk prefix-product formula.
  rw [expectedFirstReturnTime_eq_tsum_tailProbabilities
    (κ := fun n ↦ resetWalkKernel p ^ n) (P := P) (X := X) 0]
  rw [resetWalkMassSeries_eq_tsum]
  exact tsum_congr fun n ↦ resetWalkFirstReturnTail_zero_eq_prefixProduct
    (p := p) (P := P) (X := X) n

/-- If every upward move and every reset has positive probability, the realized
reset walk is irreducible. -/
lemma resetWalk_isIrreducible_of_pos_and_reset_pos
    (hp : ∀ n : ℕ, 0 < p n) (hreset : ∀ n : ℕ, 0 < 1 - p n) :
    IsIrreducibleMarkovChain P X := by
  let hReal : IsMarkovProcessRealization (fun n ↦ resetWalkKernel p ^ n) P X := inferInstance
  refine
    (isIrreducibleMarkovChain_iff_greenFunctionFrom_one_pos_offDiagonal
      (κ := fun n ↦ resetWalkKernel p ^ n) P X).2 ?_
  intro x y hxy
  by_cases hy0 : y = 0
  · subst hy0
    have hstep :
        0 < ((resetWalkKernel p ^ 1) x) ({0} : Set ℕ) := by
      rw [pow_one, resetWalkKernel, discreteMatrixKernel_apply_singleton]
      rw [resetWalkTransitionMatrix_apply_zero]
      exact ENNReal.ofReal_pos.mpr (hreset x)
    -- Proof comment: if the target is `0`, the positive reset mass gives a one-step path.
    exact greenFunctionFrom_one_pos_of_posStepMass
      (κ := fun n ↦ resetWalkKernel p ^ n) (n := 1) P X (by decide) hstep
  · have hstepToZero :
        0 < ((resetWalkKernel p ^ 1) x) ({0} : Set ℕ) := by
      rw [pow_one, resetWalkKernel, discreteMatrixKernel_apply_singleton]
      rw [resetWalkTransitionMatrix_apply_zero]
      exact ENNReal.ofReal_pos.mpr (hreset x)
    have hstepFromZero :
        0 < ((resetWalkKernel p ^ y) 0) ({y} : Set ℕ) := by
      rw [resetWalkKernelPow_apply_zero_singleton]
      rw [resetWalkPrefixProductENNReal_eq_ofReal]
      exact ENNReal.ofReal_pos.mpr (resetWalkPrefixProduct_pos p hp y)
    have hcomp :
        0 < (((resetWalkKernel p ^ y) ∘ₖ (resetWalkKernel p ^ 1)) x) ({y} : Set ℕ) :=
      compSingletonMass_pos_of_posSingletonMass hstepToZero hstepFromZero
    have hstep :
        0 < ((resetWalkKernel p ^ y.succ) x) ({y} : Set ℕ) := by
      have hkernel :
          (resetWalkKernel p ^ y) ∘ₖ (resetWalkKernel p ^ 1) =
            resetWalkKernel p ^ (1 + y) := hReal.semigroup.comp_eq 1 y
      rw [hkernel] at hcomp
      simpa only [Nat.succ_eq_add_one, Nat.add_comm 1 y] using hcomp
    -- Proof comment: otherwise, reset once to `0` and then follow the positive monotone path
    -- from `0` to `y`.
    exact
      greenFunctionFrom_one_pos_of_posStepMass
        (κ := fun n ↦ resetWalkKernel p ^ n) P X (Nat.succ_pos y) hstep

/-- If every state has a positive probability of resetting to zero and zero is
not positive recurrent, then no state of the realized reset walk is positive recurrent. -/
lemma resetWalk_notPositiveRecurrentState_of_notPositiveRecurrent_zero
    (hreset : ∀ n : ℕ, 0 < 1 - p n) (hzero : ¬ IsPositiveRecurrentState P X 0) :
    ∀ x : ℕ, ¬ IsPositiveRecurrentState P X x := by
  let hReal : IsMarkovProcessRealization (fun n ↦ resetWalkKernel p ^ n) P X := inferInstance
  intro x hx
  by_cases hx0 : x = 0
  · exact hzero (by simpa [hx0] using hx)
  · have hstep :
        0 < ((resetWalkKernel p ^ 1) x) ({0} : Set ℕ) := by
      rw [pow_one, resetWalkKernel, discreteMatrixKernel_apply_singleton]
      rw [resetWalkTransitionMatrix_apply_zero]
      exact ENNReal.ofReal_pos.mpr (hreset x)
    have hgreen : 0 < greenFunctionFrom P X 1 x 0 :=
      greenFunctionFrom_one_pos_of_posStepMass
        (κ := fun n ↦ resetWalkKernel p ^ n) (n := 1) P X (by decide) hstep
    have hhit : 0 < everHitsProbability P X x 0 :=
      (greenFunctionFrom_one_pos_iff_everHitsProbability_pos
        P X (fun n ↦ hReal.measurable_process n) x 0).1 hgreen
    have hzero_pos : IsPositiveRecurrentState P X 0 :=
      _root_.ProbabilityTheory.posRecurrent_of_everHits_pos
        (κ := fun n ↦ resetWalkKernel p ^ n) (P := P) (X := X) hx hhit
    exact hzero hzero_pos

-- The first-return tail identifies recurrence at zero with vanishing infinite survival.
-- Positive reachability from zero transports recurrence to all other states.
/-- Under a realization of the reset walk with
`0 < p_n`, the chain is recurrent exactly when the defect series
`∑ (1 - p_n)` diverges, written here as non-summability. -/
theorem resetWalk_isRecurrentMarkovChain_iff_not_summable_one_sub
    (hp : ∀ n : ℕ, 0 < p n) :
    IsRecurrentMarkovChain P X ↔ ¬ Summable (fun n : ℕ ↦ 1 - p n) := by
  let hReal : IsMarkovProcessRealization (fun n : ℕ ↦ resetWalkKernel p ^ n) P X := inferInstance
  constructor
  · intro hrec
    classical
    have hrec0 : IsRecurrentState P X 0 := hrec 0
    have hμinv :
        Kernel.Invariant ((fun n : ℕ ↦ resetWalkKernel p ^ n) 1) ((returnCycleOccupationMeasure P X 0) : Measure ℕ) := by
      simpa using
        recurrentState_returnCycleOccupationMeasure_comp_eq
          (κ := fun n : ℕ ↦ resetWalkKernel p ^ n) (P := P) (X := X) hrec0
    have hμ0_eq :
        ((returnCycleOccupationMeasure P X 0 : Measure ℕ) ({0} : Set ℕ)) = 1 := by
      -- Proof comment: time `0` contributes mass `1`, and later diagonal slices vanish because
      -- they would contradict the defining inequality `m < τ_[X,0]^1`.
      rw [returnCycleOccupationMeasure_apply_singleton, returnCycleOccupationMass,
        ENNReal.tsum_eq_add_tsum_ite 0]
      have hterm0 :
          (P 0 : Measure Ω) {ω | X 0 ω = 0 ∧ ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X 0 1 ω} = 1 := by
        have hinit :
            (P 0 : Measure Ω) {ω | X 0 ω = 0} = 1 := by
          have hpreimage : {ω | X 0 ω = 0} = X 0 ⁻¹' ({0} : Set ℕ) := by
            ext ω
            simp
          rw [
            hpreimage,
            ← Measure.map_apply (hReal.measurable_process 0) (MeasurableSet.singleton 0)
          ]
          rw [hReal.initial_eq 0]
          simp
        have hτpos : ∀ ω : Ω, (0 : ℕ∞) < iteratedEntranceTime X 0 1 ω := by
          intro ω
          have hτge1 : (1 : ℕ∞) ≤ iteratedEntranceTime X 0 1 ω := by
            simpa [iteratedEntranceTime_one] using!
              (show (1 : ℕ) ≤ MeasureTheory.hittingAfter X ({0} : Set ℕ) 1 ω from
                le_hittingAfter ω)
          exact lt_of_lt_of_le (by simp) hτge1
        have hEq :
            {ω | X 0 ω = 0 ∧ ((0 : ℕ) : ℕ∞) < iteratedEntranceTime X 0 1 ω} = {ω | X 0 ω = 0} := by
          ext ω
          simp [hτpos ω]
        rw [hEq]
        exact hinit
      have htailZero :
          ∀ i : ℕ,
            (if i = 0 then 0
            else (P 0 : Measure Ω) {ω | X i ω = 0 ∧ (i : ℕ∞) < iteratedEntranceTime X 0 1 ω}) = 0 := by
        intro i
        by_cases hi : i = 0
        · simp [hi]
        · rcases Nat.exists_eq_succ_of_ne_zero hi with ⟨n, rfl⟩
          have hempty :
              {ω | X (n + 1) ω = 0 ∧ (((n + 1 : ℕ) : ℕ∞) < iteratedEntranceTime X 0 1 ω)} = ∅ := by
            ext ω
            constructor
            · intro hω
              have hle :
                  iteratedEntranceTime X 0 1 ω ≤ n + 1 := by
                simpa [iteratedEntranceTime_one] using!
                  (MeasureTheory.hittingAfter_le_of_mem (by simp)
                    (by simpa [Set.mem_singleton_iff] using hω.1))
              exact False.elim ((not_lt_of_ge hle) hω.2)
            · simp
          rw [hempty]
          simp
      have htailEq :
          (∑' i : ℕ,
            if i = 0 then 0
            else (P 0 : Measure Ω) {ω | X i ω = 0 ∧ (i : ℕ∞) < iteratedEntranceTime X 0 1 ω}) = 0 :=
        ENNReal.tsum_eq_zero.2 htailZero
      rw [hterm0]
      have hsum :
          (1 : ℝ≥0∞) +
            (∑' i : ℕ,
              if i = 0 then 0
              else (P 0 : Measure Ω) {ω | X i ω = 0 ∧ (i : ℕ∞) < iteratedEntranceTime X 0 1 ω}) =
            ((1 : ℝ≥0∞) + 0) := by
        rw [htailEq]
      simpa using hsum
    have hμ0_pos : 0 < ((returnCycleOccupationMeasure P X 0 : Measure ℕ) ({0} : Set ℕ)) := by
      rw [hμ0_eq]
      exact zero_lt_one
    have hμ0_lt_top : ((returnCycleOccupationMeasure P X 0 : Measure ℕ) ({0} : Set ℕ)) < ∞ := by
      rw [hμ0_eq]
      simp
    have hprod :
        ∏' n : ℕ, p n = 0 :=
      (exists_nontrivial_resetWalkInvariantMeasure_iff_tprod_eq_zero p).1
        ⟨(returnCycleOccupationMeasure P X 0 : Measure ℕ), hμ0_pos, hμ0_lt_top, by simpa [pow_one] using hμinv⟩
    exact (resetWalk_tprod_eq_zero_iff_not_summable_one_sub p hp).1 hprod
  · intro hnotSummable
    have hprod : ∏' n : ℕ, p n = 0 :=
      (resetWalk_tprod_eq_zero_iff_not_summable_one_sub p hp).2 hnotSummable
    have hrec0 : IsRecurrentState P X 0 := by
      let tailEvent : ℕ → Set Ω := fun n ↦ {ω | (n : ℕ∞) < iteratedEntranceTime X 0 1 ω}
      have htail_antitone : Antitone tailEvent := by
        intro m n hmn ω hω
        have hω' : (n : ℕ∞) < iteratedEntranceTime X 0 1 ω := by
          simpa [tailEvent] using hω
        simpa [tailEvent] using lt_of_le_of_lt (by exact_mod_cast hmn) hω'
      have htail_tendsto :
          Filter.Tendsto (fun n ↦ (P 0 : Measure Ω) (tailEvent n)) Filter.atTop
            (nhds ((P 0 : Measure Ω) (⋂ n : ℕ, tailEvent n))) := by
        simpa [tailEvent] using!
          tendsto_measure_iInter_atTop (μ := (P 0 : Measure Ω))
            (fun n ↦
              (measurableSet_firstReturnTimeTail
                (κ := fun k : ℕ ↦ resetWalkKernel p ^ k) (P := P) (X := X) 0 n).nullMeasurableSet)
            htail_antitone
            ⟨0, measure_ne_top _ _⟩
      have hprefix_tendsto :
          Filter.Tendsto (fun n : ℕ ↦ (P 0 : Measure Ω) (tailEvent n)) Filter.atTop
            (𝓝 (ENNReal.ofReal (∏' n : ℕ, p n))) := by
        have hreal_tendsto :
            Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (resetWalkPrefixProduct p n)) Filter.atTop
              (𝓝 (ENNReal.ofReal (∏' n : ℕ, p n))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (resetWalkPrefixProduct_tendsto_tprod p)
        have htailEq :
            (fun n : ℕ ↦ (P 0 : Measure Ω) (tailEvent n)) =
              fun n : ℕ ↦ ENNReal.ofReal (resetWalkPrefixProduct p n) := by
          funext n
          simpa [tailEvent, resetWalkPrefixProductENNReal_eq_ofReal] using
            resetWalkFirstReturnTail_zero_eq_prefixProduct (p := p) (P := P) (X := X) n
        simpa [htailEq] using hreal_tendsto
      have hescape_meas :
          (P 0 : Measure Ω) (⋂ n : ℕ, tailEvent n) = 0 := by
        rw [tendsto_nhds_unique htail_tendsto hprefix_tendsto, hprod]
        simp
      have hescape_eq :
          (⋂ n : ℕ, tailEvent n) = {ω | iteratedEntranceTime X 0 1 ω = ⊤} := by
        ext ω
        constructor
        · intro hω
          by_contra htop
          have hfinite : ((iteratedEntranceTime X 0 1 ω).toNat : ℕ∞) = iteratedEntranceTime X 0 1 ω :=
            (ENat.natCast_toNat_eq_self).2 htop
          have hlt : ((iteratedEntranceTime X 0 1 ω).toNat : ℕ∞) < iteratedEntranceTime X 0 1 ω := by
            simpa [tailEvent] using Set.mem_iInter.1 hω (iteratedEntranceTime X 0 1 ω).toNat
          rw [← hfinite] at hlt
          exact lt_irrefl _ hlt
        · intro hω
          refine Set.mem_iInter.2 ?_
          intro n
          have hω_top : iteratedEntranceTime X 0 1 ω = ⊤ := by simpa using hω
          simpa [tailEvent, hω_top]
      have hfinite_meas :
          MeasurableSet {ω | iteratedEntranceTime X 0 1 ω < ⊤} :=
        measurableSet_firstReturnTimeFinite
          (κ := fun k : ℕ ↦ resetWalkKernel p ^ k) (P := P) (X := X) 0
      have hfinite_prob :
          (P 0 : Measure Ω) {ω | iteratedEntranceTime X 0 1 ω < ⊤} = 1 := by
        have hcompl :
            {ω | iteratedEntranceTime X 0 1 ω < ⊤}ᶜ = {ω | iteratedEntranceTime X 0 1 ω = ⊤} := by
          ext ω
          simp [lt_top_iff_ne_top]
        have hadd := prob_add_prob_compl (μ := (P 0 : Measure Ω)) hfinite_meas
        rw [hcompl, ← hescape_eq, hescape_meas, add_zero] at hadd
        simpa using hadd
      have hhit :
          (P 0 : Measure Ω) {ω | ∃ n : ℕ, 0 < n ∧ X n ω = 0} = 1 := by
        have hEq : {ω | ∃ n : ℕ, 0 < n ∧ X n ω = 0} = {ω | iteratedEntranceTime X 0 1 ω < ⊤} := by
          ext ω
          simpa [iteratedEntranceTime_one] using! (hittingAfter_singleton_lt_top_iff X 0 ω).symm
        rw [hEq]
        exact hfinite_prob
      -- Proof comment: the escape event has measure zero, so the positive-time return event has
      -- probability one and hence `0` is recurrent.
      rw [IsRecurrentState, everHitsProbability_def]
      exact (ENNReal.toReal_eq_one_iff _).2 hhit
    intro x
    by_cases hx : x = 0
    · simpa [hx] using hrec0
    · exact
        _root_.ProbabilityTheory.IsRecurrentState.of_hit_pos
          (κ := fun n : ℕ ↦ resetWalkKernel p ^ n) (P := P) (X := X)
          hrec0 (resetWalk_everHitsProbabilityPosFromZero (p := p) (P := P) (X := X) hp hx)

-- Positive recurrence at zero gives an invariant distribution with positive mass there.
-- Conversely, normalize a finite invariant measure, establish positive recurrence at zero,
-- and transport it to all other states by positive reachability.
/-- Under a realization of the reset walk with
`0 < p_n`, the chain is positive recurrent exactly when the mass series
`M = ∑_{n=0}^\infty ∏_{k=0}^{n-1} p_k` is finite. -/
theorem resetWalk_isPositiveRecurrentMarkovChain_iff_massSeries_lt_top
    (hp : ∀ n : ℕ, 0 < p n) :
    IsPositiveRecurrentMarkovChain P X ↔ resetWalkMassSeries p < ∞ := by
  constructor
  · intro hX
    obtain ⟨π, hπinv, hπ0_pos⟩ :=
      existsInvariantDistribution_of_posRecurrent
        (κ := fun n : ℕ ↦ resetWalkKernel p ^ n) (P := P) (X := X) 0 (hX 0)
    have hπinv_one : Kernel.Invariant (resetWalkKernel p) (π : Measure ℕ) := by
      simpa [pow_one] using hπinv
    have hmass :
        (π : Measure ℕ) {0} * resetWalkMassSeries p < ∞ := by
      have hEq :
          (π : Measure ℕ) {0} * resetWalkMassSeries p = 1 := by
        calc
          (π : Measure ℕ) {0} * resetWalkMassSeries p
            = (π : Measure ℕ) Set.univ := by
                symm
                exact
                  invariantMeasure_univ_eq_singletonZero_mul_massSeries
                    p (π : Measure ℕ) hπinv_one
          _ = 1 := by simp
      simp [hEq]
    rcases (ENNReal.mul_lt_top_iff).mp hmass with hfinite | hzero | hseries_zero
    · exact hfinite.2
    · exact (hπ0_pos.ne' hzero).elim
    · simp [hseries_zero]
  · intro hmass_lt_top
    have hsummableNN :
        Summable (fun n : ℕ ↦
          (show NNReal from
            ⟨resetWalkPrefixProduct p n, resetWalkPrefixProduct_nonneg p n⟩)) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa [resetWalkMassSeries, resetWalkPrefixProductENNReal] using hmass_lt_top.ne
    have hsummable : Summable (resetWalkPrefixProduct p) :=
      NNReal.summable_coe.2 hsummableNN
    obtain ⟨μ, hμ0_pos, hμinv, hμ_univ_lt_top⟩ :=
      (exists_resetWalkInvariantMeasure_iff_summable p).2 hsummable
    have hμ_univ_pos : 0 < μ Set.univ := by
      exact lt_of_lt_of_le hμ0_pos (MeasureTheory.measure_mono (by simp))
    let π : ProbabilityMeasure ℕ :=
      ⟨(μ Set.univ)⁻¹ • μ, by
        refine isProbabilityMeasure_iff.2 ?_
        rw [Measure.smul_apply]
        exact ENNReal.inv_mul_cancel hμ_univ_pos.ne' (ne_of_lt hμ_univ_lt_top)⟩
    have hπinv :
        Kernel.Invariant ((fun n : ℕ ↦ resetWalkKernel p ^ n) 1) (π : Measure ℕ) := by
      simpa [π, pow_one] using
        (Kernel.Invariant.smul hμinv (μ Set.univ)⁻¹)
    have hπ0_pos : 0 < (π : Measure ℕ) ({0} : Set ℕ) := by
      change 0 < (((μ Set.univ)⁻¹ : ℝ≥0∞) • μ) ({0} : Set ℕ)
      rw [Measure.smul_apply]
      exact ENNReal.mul_pos
        (by simp [hμ_univ_pos.ne', hμ_univ_lt_top.ne])
        hμ0_pos.ne'
    have hpos0 : IsPositiveRecurrentState P X 0 :=
      posRecurrent_of_invariantMass_pos
        (κ := fun n : ℕ ↦ resetWalkKernel p ^ n) (P := P) (X := X) hπinv hπ0_pos
    intro x
    by_cases hx : x = 0
    · simpa [hx] using hpos0
    · exact
        posRecurrent_of_everHits_pos
          (κ := fun n : ℕ ↦ resetWalkKernel p ^ n) (P := P) (X := X)
          hpos0 (resetWalk_everHitsProbabilityPosFromZero (p := p) (P := P) (X := X) hp hx)

end ResetWalkRealization

end ProbabilityTheory
