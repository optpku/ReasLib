/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.MatrixAction
public import ReasLib.Probability.Process.Markov.IrreducibleRecurrence
public import ReasLib.Probability.Process.Markov.Restart
public import ReasLib.Probability.Process.Markov.ReturnCycle
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The reflected nearest-neighbor walk on the natural numbers

The walk moves from zero to one with certainty. At a positive state it
moves right with probability `r` and left with probability `1 - r`.

For `0 < r < 1 / 2`, the geometric invariant weights normalize to a
stationary probability distribution and every state is positive recurrent.
At `r = 1 / 2` all states are null recurrent. For `1 / 2 < r ≤ 1` all
states are transient.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.ReflectedNatWalk

/-- The reflected nearest-neighbor transition matrix with right-step probability `r ∈ [0, 1]`.
From zero the walk moves to one with probability one. From `n + 1`, it moves left to `n`
with probability `1 - r` and right to `n + 2` with probability `r`. -/
@[expose] def transitionMatrix (r : Set.Icc (0 : ENNReal) 1) : ℕ → ℕ → ENNReal
  | 0, 1 => 1
  | 0, _ => 0
  | n + 1, m =>
      if m = n then 1 - (r : ENNReal) else if m = n + 2 then (r : ENNReal) else 0

section Realization

variable {Ω : Type*} [MeasurableSpace Ω]
variable {r : Set.Icc (0 : ENNReal) 1} {P : ℕ → ProbabilityMeasure Ω} {X : ℕ → Ω → ℕ}
variable [IsMarkovProcessRealization
  (fun n : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ n) P X]

/-- The probability of a one-step state slice in the reflected walk is exactly
the corresponding matrix entry. -/
private theorem figure17_2_timeOne_stateEvent
    (x y : ℕ) :
    (P x : Measure Ω) {ω | X 1 ω = y} = transitionMatrix r x y := by
  let hReal :
      IsMarkovProcessRealization
        (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X := inferInstance
  have hTransition :
      ((P x : Measure Ω).map (X 1)) ({y} : Set ℕ) =
        ((discreteMatrixKernel (transitionMatrix r) ^ 1) x) ({y} : Set ℕ) :=
    congrArg (fun μ : Measure ℕ ↦ μ ({y} : Set ℕ)) (hReal.transition_eq x 1)
  have hKernel :
      discreteMatrixKernel (transitionMatrix r) x ({y} : Set ℕ) =
        transitionMatrix r x y := by
    rw [discreteMatrixKernel_apply, Measure.sum_apply _ (measurableSet_singleton y)]
    simpa using
      (Measure.sum_smul_dirac_singleton
        (f := fun z : ℕ ↦ transitionMatrix r x z) (a := y))
  rw [pow_one, hKernel] at hTransition
  -- Proof comment: after reducing the one-step kernel power, the singleton mass is exactly the
  -- corresponding discrete-matrix entry.
  simpa [Measure.map_apply, hReal.measurable_process 1] using! hTransition

/-- The positive-time hit event of a fixed state in the reflected walk is
measurable. -/
private theorem figure17_2_measurableSet_exists_positiveEq
    [hReal : IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X]
    (x : ℕ) :
    MeasurableSet {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} := by
  have hUnion :
      {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = ⋃ n : ℕ, {ω | 0 < n ∧ X n ω = x} := by
    ext ω
    simp
  rw [hUnion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  by_cases hn : 0 < n
  · have hset : {ω | 0 < n ∧ X n ω = x} = X n ⁻¹' ({x} : Set ℕ) := by
      ext ω
      simp [hn]
    rw [hset]
    exact (hReal.measurable_process n) (measurableSet_singleton x)
  · have hset : {ω | 0 < n ∧ X n ω = x} = (∅ : Set Ω) := by
      ext ω
      simp [hn]
    rw [hset]
    simp

/-- A state-membership event at time `j ≤ n` is measurable in the
generated filtration at time `n` for the the reflected walk realization. -/
private theorem figure17_2_measurableSet_mem_of_le_generatedFiltration
    {j n : ℕ} (hjn : j ≤ n) (A : Set ℕ) :
    MeasurableSet[generatedFiltrationSpace X n] {ω | X j ω ∈ A} := by
  have hXj_meas : Measurable[generatedFiltrationSpace X n] (X j) := by
    refine Measurable.of_comap_le ?_
    exact le_iSup_of_le j <| le_iSup_of_le hjn le_rfl
  -- Proof comment: on the discrete state space `ℕ`, every subset is measurable.
  simpa [Set.preimage, Set.mem_ofPred_eq] using hXj_meas MeasurableSet.of_discrete

/-- A positive `n`-step singleton mass followed by a positive one-step
singleton mass yields a positive `(n + 1)`-step singleton mass. -/
private theorem figure17_2_discreteKernel_singleton_pos_succ
    {x y z : ℕ} {n : ℕ}
    (hxy : 0 <
      ((discreteMatrixKernel (transitionMatrix r) ^ n) x) ({y} : Set ℕ))
    (hyz : 0 <
      (discreteMatrixKernel (transitionMatrix r) y) ({z} : Set ℕ)) :
    0 <
      ((discreteMatrixKernel (transitionMatrix r) ^ (n + 1)) x) ({z} : Set ℕ) := by
  let κ : Kernel ℕ ℕ := discreteMatrixKernel (transitionMatrix r)
  have hmeas : Measurable fun w : ℕ ↦ κ w ({z} : Set ℕ) :=
    Kernel.measurable_coe κ (MeasurableSet.singleton z)
  have hySupport : y ∈ Function.support fun w : ℕ ↦ κ w ({z} : Set ℕ) := by
    change (κ y) ({z} : Set ℕ) ≠ 0
    exact ne_of_gt hyz
  have hsupportPos :
      0 < ((κ ^ n) x) (Function.support fun w : ℕ ↦ κ w ({z} : Set ℕ)) :=
    measure_pos_of_superset (Set.singleton_subset_iff.mpr hySupport) hxy.ne'
  -- Proof comment: the positive intermediate state `y` belongs to the integrand support, so the
  -- successor-step lintegral is strictly positive.
  rw [Kernel.pow_succ_apply_eq_lintegral κ n x (measurableSet_singleton z)]
  rw [MeasureTheory.lintegral_pos_iff_support hmeas]
  exact hsupportPos

/-- Following `n` successive right jumps from `x` has strictly positive
`n`-step mass under the the reflected walk kernel whenever the right-jump probability is positive. -/
private theorem figure17_2_rightPathStepMass_pos
    (hr0 : 0 < (r : ENNReal)) (x : ℕ) :
    ∀ n : ℕ,
      0 <
        ((discreteMatrixKernel (transitionMatrix r) ^ n) x) ({x + n} : Set ℕ) := by
  intro n
  induction n generalizing x with
  | zero =>
      -- Proof comment: the zero-step kernel is the identity, so it charges the starting point.
      rw [pow_zero]
      simpa using!
        (show 0 < (Kernel.id x) ({x} : Set ℕ) by
          rw [Kernel.id_apply]
          simp)
  | succ n ih =>
      have hrest :
          0 <
            ((discreteMatrixKernel (transitionMatrix r) ^ n) x)
              ({x + n} : Set ℕ) := ih x
      have hlast :
          0 <
            (discreteMatrixKernel (transitionMatrix r) (x + n))
              ({x + (n + 1)} : Set ℕ) := by
        rw [discreteMatrixKernel_apply_singleton]
        by_cases hxn : x + n = 0
        · have hx0 : x = 0 := by omega
          have hn0 : n = 0 := by omega
          subst hx0
          subst hn0
          simp [transitionMatrix]
        · rcases Nat.exists_eq_succ_of_ne_zero hxn with ⟨m, hm⟩
          rw [hm]
          have hstep : x + (n + 1) = m + 2 := by omega
          simpa [transitionMatrix, hstep] using hr0
      exact figure17_2_discreteKernel_singleton_pos_succ hrest hlast

/-- Following `n` successive left jumps from `x + n` back to `x` has
strictly positive mass whenever the left-jump probability is positive. -/
private theorem figure17_2_leftPathStepMass_pos
    (hr1 : (r : ENNReal) < 1) (x : ℕ) :
    ∀ n : ℕ,
      0 <
        ((discreteMatrixKernel (transitionMatrix r) ^ n) (x + n)) ({x} : Set ℕ) := by
  have hleft : 0 < 1 - (r : ENNReal) := by
    exact tsub_pos_of_lt hr1
  intro n
  induction n generalizing x with
  | zero =>
      -- Proof comment: the zero-step kernel is the identity, so it charges the starting point.
      rw [pow_zero]
      simpa using!
        (show 0 < (Kernel.id x) ({x} : Set ℕ) by
          rw [Kernel.id_apply]
          simp)
  | succ n ih =>
      have hrest :
          0 <
            ((discreteMatrixKernel (transitionMatrix r) ^ n) ((x + 1) + n))
              ({x + 1} : Set ℕ) := by
        simpa [Nat.add_assoc] using ih (x + 1)
      have hlast :
          0 <
            (discreteMatrixKernel (transitionMatrix r) (x + 1)) ({x} : Set ℕ) := by
        rw [discreteMatrixKernel_apply_singleton]
        simpa [transitionMatrix] using hleft
      -- Proof comment: follow the already-positive path from `x + (n + 1)` down to `x + 1`,
      -- then take one final left jump to `x`.
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        figure17_2_discreteKernel_singleton_pos_succ hrest hlast

/-- A strictly positive finite-step singleton mass already forces the
corresponding ever-hit probability to be strictly positive. -/
private theorem figure17_2_everHitsProbability_pos_of_posStepMass
    {x y n : ℕ} (hn : 0 < n)
    (hstep :
      0 < ((discreteMatrixKernel (transitionMatrix r) ^ n) x) ({y} : Set ℕ)) :
    0 < everHitsProbability P X x y := by
  let hReal :
      IsMarkovProcessRealization
        (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X := inferInstance
  have hslice :
      0 < (P x : Measure Ω) {ω | X n ω = y} := by
    have hpreimage : {ω | X n ω = y} = X n ⁻¹' ({y} : Set ℕ) := by
      ext ω
      simp
    rw [hpreimage]
    rw [← Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton y)]
    rw [hReal.transition_eq x n]
    simpa using hstep
  have hsubset :
      {ω | X n ω = y} ⊆ {ω | ∃ m : ℕ, 0 < m ∧ X m ω = y} := by
    intro ω hω
    exact ⟨n, hn, hω⟩
  have hhit_enn :
      0 < (P x : Measure Ω) {ω | ∃ m : ℕ, 0 < m ∧ X m ω = y} := by
    -- Proof comment: the concrete time-`n` slice sits inside the positive-time ever-hit event.
    exact lt_of_lt_of_le hslice (measure_mono hsubset)
  -- Proof comment: the ever-hit probability is the real mass of that positive event.
  rw [everHitsProbability_def, Measure.real_def]
  exact ENNReal.toReal_pos hhit_enn.ne' (measure_ne_top (P x : Measure Ω) _)

/-- From any state strictly below `x`, the the reflected walk walk has positive
probability to hit `x` by following a finite right-moving path. -/
private theorem figure17_2_everHitsProbability_fromBelow_pos
    (hr0 : 0 < (r : ENNReal)) {y x : ℕ} (hyx : y < x) :
    0 < everHitsProbability P X y x := by
  have hstep :
      0 <
        ((discreteMatrixKernel (transitionMatrix r) ^ (x - y)) y)
          ({x} : Set ℕ) := by
    -- Proof comment: the monotone right path of length `x - y` reaches `x` with positive mass.
    simpa [Nat.add_sub_of_le hyx.le] using
      figure17_2_rightPathStepMass_pos (r := r) hr0 y (x - y)
  -- Proof comment: any strictly positive finite-step mass already yields a strictly positive
  -- ever-hit probability.
  exact
    figure17_2_everHitsProbability_pos_of_posStepMass
      (r := r) (P := P) (X := X) (Nat.sub_pos_of_lt hyx) hstep

/-- `tailNoHitLocal X y n` is the event that after time `n` the path
never visits `y` again. -/
private def tailNoHitLocal (Y : ℕ → Ω → ℕ) (y : ℕ) (n : ℕ) : Set Ω :=
  ⋂ M : ℕ, noHitHorizon Y y n M

/-- Tail no-hit events are measurable. -/
private theorem figure17_2_measurableSet_tailNoHitLocal
    (r : Set.Icc (0 : ENNReal) 1)
    [IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X]
    (y n : ℕ) :
    MeasurableSet (tailNoHitLocal X y n) := by
  -- Proof comment: the tail event is the countable intersection of the measurable finite-horizon
  -- no-hit events.
  refine MeasurableSet.iInter fun M ↦ ?_
  exact measurableSet_noHitHorizon (κ := fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) (P := P) (X := X) y n M

/-- The tail no-hit event is exactly the complement of the shifted
future-hit event. -/
private theorem figure17_2_tailNoHitLocal_compl_eq_futureHit
    (y n : ℕ) :
    (tailNoHitLocal X y n)ᶜ = {ω | ∃ m : ℕ, 0 < m ∧ X (n + m) ω = y} := by
  ext ω
  constructor
  · intro hω
    by_contra hhit
    apply hω
    refine Set.mem_iInter.2 ?_
    intro M
    intro m hm hmM
    exact fun hmEq ↦ hhit ⟨m, hm, hmEq⟩
  · rintro ⟨m, hm, hmEq⟩ hω
    exact (Set.mem_iInter.1 hω m) m hm le_rfl hmEq

/-- After fixing the time-`1` state to `z + 1`, the probability of
eventually hitting `0` factors by the hit probability from the restarted chain at `z + 1`. -/
private theorem figure17_2_measure_inter_prefix_futureHitZero_eq_mul
    (r : Set.Icc (0 : ENNReal) 1)
    [IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X]
    {z start : ℕ} {A : Set Ω}
    (hA_meas : MeasurableSet[generatedFiltrationSpace X 1] A)
    (hA_sub : A ⊆ {ω | X 1 ω = z + 1}) :
    (P start : Measure Ω).real (A ∩ {ω | ∃ m : ℕ, 0 < m ∧ X (1 + m) ω = 0}) =
      everHitsProbability P X (z + 1) 0 * (P start : Measure Ω).real A := by
  have hF_nonneg : 0 ≤ everHitsProbability P X (z + 1) 0 := by
    rw [everHitsProbability_def]
    exact MeasureTheory.measureReal_nonneg
  simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hF_nonneg] using
    congrArg ENNReal.toReal (measure_inter_futureHit_eq_mul
      (κ := fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k)
      (P := P) (X := X) (x := start) (z := 0) hA_meas hA_sub)

/-- Finite no-hit horizons in the reflected walk split according to the
strictly positive state visited at time `1`. -/
private theorem figure17_2_noHitHorizon_step_decomposition
    (start M : ℕ) :
    (P start : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
      ∑' z : ℕ,
        (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
          (transitionMatrix r start (z + 1)) := by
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
    exact ((inferInstance : IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X).measurable_process 1
        (measurableSet_singleton (z + 1))).inter
      (measurableSet_noHitHorizon (κ := fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) (P := P) (X := X)
        0 1 M)
  have hslices :
      ∀ z : ℕ,
        (P start : Measure Ω) (A z ∩ noHitHorizon X 0 1 M) =
          (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
            (P start : Measure Ω) (A z) := by
    intro z
    have hA_meas : MeasurableSet[generatedFiltrationSpace X 1] (A z) := by
      simpa [A] using
        figure17_2_measurableSet_mem_of_le_generatedFiltration
          (X := X) (j := 1) (n := 1) le_rfl ({z + 1} : Set ℕ)
    have hA_sub : A z ⊆ {ω | X 1 ω = z + 1} := by
      intro ω hω
      exact hω
    exact measure_inter_prefix_noHitHorizon_eq_mul
      (κ := fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) (x := start) (z := 0) (M := M)
      hA_meas hA_sub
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
    _ = ∑' z : ℕ,
          (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
            (transitionMatrix r start (z + 1)) := by
              refine tsum_congr fun z ↦ ?_
              rw [figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) start (z + 1)]

/-- Starting from `0`, the finite no-hit horizons are exactly the
shifted finite no-hit horizons from `1`. -/
private theorem figure17_2_noHitHorizon_zero_eq_from_one
    (r : Set.Icc (0 : ENNReal) 1)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ n) P X]
    (M : ℕ) :
    (P 0 : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
      (P 1 : Measure Ω) (noHitHorizon X 0 0 M) := by
  calc
    (P 0 : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
        ∑' z : ℕ,
          (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
            transitionMatrix r 0 (z + 1) := by
              exact figure17_2_noHitHorizon_step_decomposition (r := r) (P := P) (X := X) 0 M
    _ = (P 1 : Measure Ω) (noHitHorizon X 0 0 M) * 1 := by
          rw [ENNReal.tsum_eq_add_tsum_ite 0]
          have htail :
              (∑' x : ℕ,
                if x = 0 then 0
                else
                  (P (x + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                    transitionMatrix r 0 (x + 1)) = 0 := by
            refine ENNReal.tsum_eq_zero.2 ?_
            intro x
            by_cases hx : x = 0
            · simp [hx]
            · simp [hx, transitionMatrix]
          have hcollapse :=
            congrArg
              (fun t : ENNReal ↦
                (P 1 : Measure Ω) (noHitHorizon X 0 0 M) * 1 + t)
              htail
          simpa [transitionMatrix] using hcollapse
    _ = (P 1 : Measure Ω) (noHitHorizon X 0 0 M) := by simp

/-- From state `1`, a finite no-hit horizon advances only through the
right jump to `2`. -/
private theorem figure17_2_noHitHorizon_step_one
    (M : ℕ) :
    (P 1 : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
      (P 2 : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) := by
  calc
    (P 1 : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
        ∑' z : ℕ,
          (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
            transitionMatrix r 1 (z + 1) := by
              exact figure17_2_noHitHorizon_step_decomposition (r := r) (P := P) (X := X) 1 M
    _ = (P 2 : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) := by
          rw [ENNReal.tsum_eq_add_tsum_ite 1]
          have htail :
              (∑' x : ℕ,
                if x = 1 then 0
                else
                  (P (x + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                    transitionMatrix r 1 (x + 1)) = 0 := by
            refine ENNReal.tsum_eq_zero.2 ?_
            intro x
            by_cases hx : x = 1
            · simp [hx]
            · simp [hx, transitionMatrix]
          have hcollapse :=
            congrArg
              (fun t : ENNReal ↦
                (P 2 : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) + t)
              htail
          simpa [transitionMatrix] using hcollapse

/-- From state `n + 2`, a finite no-hit horizon decomposes into the
left move to `n + 1` and the right move to `n + 3`. -/
private theorem figure17_2_noHitHorizon_step_succ
    (n M : ℕ) :
    (P (n + 2) : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
      (P (n + 1) : Measure Ω) (noHitHorizon X 0 0 M) * (1 - (r : ENNReal)) +
        (P (n + 3) : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) := by
  calc
    (P (n + 2) : Measure Ω) (noHitHorizon X 0 0 (M + 1)) =
        ∑' z : ℕ,
          (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
            transitionMatrix r (n + 2) (z + 1) := by
              exact
                figure17_2_noHitHorizon_step_decomposition
                  (r := r) (P := P) (X := X) (n + 2) M
    _ = (P (n + 1) : Measure Ω) (noHitHorizon X 0 0 M) * (1 - (r : ENNReal)) +
          ((P (n + 3) : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) +
            ∑' z : ℕ,
              if z = n then 0
              else if z = n + 2 then 0
              else
                (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                  transitionMatrix r (n + 2) (z + 1)) := by
            rw [ENNReal.tsum_eq_add_tsum_ite n]
            have htail :
                (∑' x : ℕ,
                  if x = n then 0
                  else
                    (P (x + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                      transitionMatrix r (n + 2) (x + 1)) =
                  (P (n + 3) : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) +
                    ∑' z : ℕ,
                      if z = n then 0
                      else if z = n + 2 then 0
                      else
                        (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                          transitionMatrix r (n + 2) (z + 1) := by
              rw [ENNReal.tsum_eq_add_tsum_ite (n + 2)]
              have htail' :
                  (∑' z : ℕ,
                    if z = n + 2 then 0
                    else
                      (if z = n then 0
                      else
                        (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                          transitionMatrix r (n + 2) (z + 1))) =
                    ∑' z : ℕ,
                      if z = n then 0
                      else if z = n + 2 then 0
                      else
                        (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                          transitionMatrix r (n + 2) (z + 1) := by
                refine tsum_congr fun z ↦ ?_
                by_cases hz1 : z = n
                · simp [hz1]
                · by_cases hz2 : z = n + 2
                  · simp [hz1, hz2]
                  · simp [hz1, hz2]
              have hcollapse :=
                congrArg
                  (fun t : ENNReal ↦
                    (P (n + 3) : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) + t)
                  htail'
              simpa [transitionMatrix] using hcollapse
            have hcollapse :=
              congrArg
                (fun t : ENNReal ↦
                  (P (n + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                    (1 - (r : ENNReal)) + t)
                htail
            simpa [transitionMatrix, add_assoc] using hcollapse
    _ = (P (n + 1) : Measure Ω) (noHitHorizon X 0 0 M) * (1 - (r : ENNReal)) +
          (P (n + 3) : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) := by
            have htail :
                (∑' z : ℕ,
                  if z = n then 0
                  else if z = n + 2 then 0
                  else
                    (P (z + 1) : Measure Ω) (noHitHorizon X 0 0 M) *
                      transitionMatrix r (n + 2) (z + 1)) = 0 := by
              refine ENNReal.tsum_eq_zero.2 ?_
              intro z
              by_cases hz1 : z = n
              · simp [hz1]
              · by_cases hz2 : z = n + 2
                · simp [hz1, hz2]
                · simp [hz1, hz2, transitionMatrix]
            have hcollapse :=
              congrArg
                (fun t : ENNReal ↦
                  (P (n + 1) : Measure Ω) (noHitHorizon X 0 0 M) * (1 - (r : ENNReal)) +
                    ((P (n + 3) : Measure Ω) (noHitHorizon X 0 0 M) *
                      (r : ENNReal) + t))
                htail
            simpa [add_assoc] using hcollapse

/-- The positive-time return probability at `0` is the hit probability
of `0` when the chain is started from `1`. -/
private theorem figure17_2_returnProbability_zero_eq_hitProbability_one_zero
    [hReal : IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X] :
    everHitsProbability P X 0 0 = everHitsProbability P X 1 0 := by
  let μ0 : Measure Ω := P 0
  let μ1 : Measure Ω := P 1
  let hitWithin : ℕ → Set Ω := fun M ↦ {ω | ∃ n ∈ Set.Icc 1 M, X n ω = 0}
  let hitEvent : Set Ω := {ω | ∃ n : ℕ, 0 < n ∧ X n ω = 0}
  have hhitWithin_eq_compl :
      ∀ M : ℕ, hitWithin M = (noHitHorizon X 0 0 M)ᶜ := by
    intro M
    ext ω
    constructor
    · intro hω hnohit
      rcases hω with ⟨n, hn, hnx⟩
      exact (hnohit n hn.1 hn.2 (by simpa [zero_add] using hnx)).elim
    · intro hω
      by_contra hhit
      exact hω <| by
        intro n hn1 hnM hnEq
        exact hhit ⟨n, ⟨hn1, hnM⟩, by simpa [zero_add] using hnEq⟩
  have hfinite_eq :
      ∀ M : ℕ, μ0.real (hitWithin (M + 1)) = μ1.real (hitWithin M) := by
    intro M
    have hμ0 :
        μ0.real (hitWithin (M + 1)) = 1 - μ0.real (noHitHorizon X 0 0 (M + 1)) := by
      rw [hhitWithin_eq_compl (M + 1), probReal_compl_eq_one_sub (μ := μ0)]
      exact measurableSet_noHitHorizon (κ := fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) (P := P) (X := X) 0 0 (M + 1)
    have hμ1 :
        μ1.real (hitWithin M) = 1 - μ1.real (noHitHorizon X 0 0 M) := by
      rw [hhitWithin_eq_compl M, probReal_compl_eq_one_sub (μ := μ1)]
      exact measurableSet_noHitHorizon (κ := fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) (P := P) (X := X) 0 0 M
    -- Proof comment: the deterministic first step `0 → 1` identifies the bounded hit event from
    -- `0` within `M + 1` steps with the bounded hit event from `1` within `M` steps.
    rw [hμ0, hμ1]
    congr 1
    simpa [Measure.real_def] using
      congrArg ENNReal.toReal
        (figure17_2_noHitHorizon_zero_eq_from_one (r := r) (P := P) (X := X) M)
  have hhitEvent_union :
      hitEvent = ⋃ M : ℕ, hitWithin (M + 1) := by
    ext ω
    constructor
    · rintro ⟨n, hn, hnx⟩
      exact Set.mem_iUnion.2 ⟨n, ⟨n, ⟨by simpa using! hn, Nat.le_succ n⟩, hnx⟩⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨M, hM⟩
      rcases hM with ⟨n, hn, hnx⟩
      exact ⟨n, hn.1, hnx⟩
  have hhitWithin_union :
      hitEvent = ⋃ M : ℕ, hitWithin M := by
    ext ω
    constructor
    · rintro ⟨n, hn, hnx⟩
      exact Set.mem_iUnion.2 ⟨n, ⟨n, ⟨hn, le_rfl⟩, hnx⟩⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨M, hM⟩
      rcases hM with ⟨n, hn, hnx⟩
      exact ⟨n, hn.1, hnx⟩
  have hmono0 : Directed (· ⊆ ·) fun M : ℕ ↦ hitWithin (M + 1) := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro ω hω
      rcases hω with ⟨n, hn, hnx⟩
      exact ⟨n, ⟨hn.1, le_trans hn.2 (Nat.succ_le_succ (le_max_left i j))⟩, hnx⟩
    · intro ω hω
      rcases hω with ⟨n, hn, hnx⟩
      exact ⟨n, ⟨hn.1, le_trans hn.2 (Nat.succ_le_succ (le_max_right i j))⟩, hnx⟩
  have hmono1 : Directed (· ⊆ ·) hitWithin := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro ω hω
      rcases hω with ⟨n, hn, hnx⟩
      exact ⟨n, ⟨hn.1, le_trans hn.2 (le_max_left i j)⟩, hnx⟩
    · intro ω hω
      rcases hω with ⟨n, hn, hnx⟩
      exact ⟨n, ⟨hn.1, le_trans hn.2 (le_max_right i j)⟩, hnx⟩
  have hμ0_union :
      μ0 (⋃ M : ℕ, hitWithin (M + 1)) = ⨆ M : ℕ, μ0 (hitWithin (M + 1)) := hmono0.measure_iUnion
  have hμ1_union :
      μ1 (⋃ M : ℕ, hitWithin M) = ⨆ M : ℕ, μ1 (hitWithin M) := hmono1.measure_iUnion
  have hsups_eq :
      ⨆ M : ℕ, μ0 (hitWithin (M + 1)) = ⨆ M : ℕ, μ1 (hitWithin M) := by
    apply le_antisymm
    · refine iSup_le fun M ↦ ?_
      have hEq : μ0 (hitWithin (M + 1)) = μ1 (hitWithin M) := by
        exact
          (ENNReal.toReal_eq_toReal_iff'
            (measure_ne_top μ0 (hitWithin (M + 1)))
            (measure_ne_top μ1 (hitWithin M))).mp (by
              simpa [Measure.real_def] using hfinite_eq M)
      rw [hEq]
      exact le_iSup (fun N : ℕ ↦ μ1 (hitWithin N)) M
    · refine iSup_le fun M ↦ ?_
      have hEq : μ0 (hitWithin (M + 1)) = μ1 (hitWithin M) := by
        exact
          (ENNReal.toReal_eq_toReal_iff'
            (measure_ne_top μ0 (hitWithin (M + 1)))
            (measure_ne_top μ1 (hitWithin M))).mp (by
              simpa [Measure.real_def] using hfinite_eq M)
      rw [← hEq]
      exact le_iSup (fun N : ℕ ↦ μ0 (hitWithin (N + 1))) M
  -- Proof comment: both eventual positive-time hit events are directed unions of bounded
  -- horizons, so the finite-horizon equality passes to the full ever-hit probabilities.
  calc
    everHitsProbability P X 0 0 = μ0.real hitEvent := by
      simpa [hitEvent] using! (show everHitsProbability P X 0 0 =
        (P 0 : Measure Ω).real {ω | ∃ n : ℕ, 0 < n ∧ X n ω = 0} by
          rw [everHitsProbability_def])
    _ = μ0.real (⋃ M : ℕ, hitWithin (M + 1)) := by
          rw [hhitEvent_union]
    _ = (⨆ M : ℕ, μ0 (hitWithin (M + 1))).toReal := by
          rw [Measure.real_def, hμ0_union]
    _ = (⨆ M : ℕ, μ1 (hitWithin M)).toReal := by
          rw [hsups_eq]
    _ = μ1.real (⋃ M : ℕ, hitWithin M) := by
          rw [Measure.real_def, hμ1_union]
    _ = μ1.real hitEvent := by
          rw [hhitWithin_union]
    _ = everHitsProbability P X 1 0 := by
      simpa [hitEvent] using! (show (P 1 : Measure Ω).real {ω | ∃ n : ℕ, 0 < n ∧ X n ω = 0} =
        everHitsProbability P X 1 0 by
          rw [everHitsProbability_def])

/-- The eventual hit probability of `0` from state `1` splits over the
two possible first-step outcomes. -/
private theorem figure17_2_hitProbability_zero_step_one
    (r : Set.Icc (0 : ENNReal) 1)
    [IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X] :
    everHitsProbability P X 1 0 = (1 - (r : ENNReal)).toReal + (r : ENNReal).toReal * everHitsProbability P X 2 0 := by
  let μ1 : Measure Ω := P 1
  let hitEvent : Set Ω := {ω | ∃ m : ℕ, 0 < m ∧ X m ω = 0}
  let futureHit : Set Ω := {ω | ∃ m : ℕ, 0 < m ∧ X (1 + m) ω = 0}
  let B0 : Set Ω := {ω | X 1 ω = 0}
  let B2 : Set Ω := {ω | X 1 ω = 2}
  let Bad : Set Ω := {ω | X 1 ω ≠ 0 ∧ X 1 ω ≠ 2}
  let hReal :
      IsMarkovProcessRealization
        (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X := inferInstance
  have hB0_meas : MeasurableSet B0 := by
    change MeasurableSet (X 1 ⁻¹' ({0} : Set ℕ))
    exact hReal.measurable_process 1 (measurableSet_singleton 0)
  have hB2_meas : MeasurableSet B2 := by
    change MeasurableSet (X 1 ⁻¹' ({2} : Set ℕ))
    exact hReal.measurable_process 1 (measurableSet_singleton 2)
  have hB0_mass :
      μ1.real B0 = (1 - (r : ENNReal)).toReal := by
    simpa [μ1, B0, Measure.real_def] using!
      congrArg ENNReal.toReal (figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) 1 0)
  have hB2_mass :
      μ1.real B2 = (r : ENNReal).toReal := by
    simpa [μ1, B2, Measure.real_def, transitionMatrix] using
      congrArg ENNReal.toReal (figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) 1 2)
  have hgood_prob : μ1 (B0 ∪ B2) = 1 := by
    calc
      μ1 (B0 ∪ B2) = μ1 B0 + μ1 B2 := by
        rw [measure_union]
        · refine Set.disjoint_left.2 ?_
          intro ω hω0 hω2
          have : (0 : ℕ) = 2 := hω0.symm.trans hω2
          omega
        · exact hB2_meas
      _ = (1 - (r : ENNReal)) + (r : ENNReal) := by
            rw [figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) 1 0,
              figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) 1 2]
            simp [transitionMatrix]
      _ = 1 := by
            exact tsub_add_cancel_of_le r.2.2
  have hBad_zero : μ1 Bad = 0 := by
    have hEq : Bad = (B0 ∪ B2)ᶜ := by
      ext ω
      simp [Bad, B0, B2]
    rw [hEq]
    exact (prob_compl_eq_zero_iff (hB0_meas.union hB2_meas)).2 hgood_prob
  have hfuture_meas : MeasurableSet futureHit := by
    change MeasurableSet {ω | ∃ m : ℕ, 0 < m ∧ X (1 + m) ω = 0}
    rw [← figure17_2_tailNoHitLocal_compl_eq_futureHit (X := X) 0 1]
    simpa using
      (figure17_2_measurableSet_tailNoHitLocal (r := r) (P := P) (X := X) 0 1).compl
  have hhitEvent_meas : MeasurableSet hitEvent := by
    simpa [hitEvent] using
      figure17_2_measurableSet_exists_positiveEq (r := r) (P := P) (X := X) 0
  have hBad_meas : MeasurableSet Bad := by
    have hEq : Bad = (B0 ∪ B2)ᶜ := by
      ext ω
      simp [Bad, B0, B2]
    rw [hEq]
    exact (hB0_meas.union hB2_meas).compl
  have hBad_hit_zero : μ1 (Bad ∩ hitEvent) = 0 := by
    refine measure_mono_null ?_ hBad_zero
    intro ω hω
    exact hω.1
  have hdecomp :
      hitEvent = (B0 ∪ (B2 ∩ futureHit)) ∪ (Bad ∩ hitEvent) := by
    ext ω
    constructor
    · rintro hω
      by_cases h0 : X 1 ω = 0
      · exact Or.inl (Or.inl h0)
      · by_cases h2 : X 1 ω = 2
        · refine Or.inl (Or.inr ⟨h2, ?_⟩)
          rcases hω with ⟨m, hm, hmEq⟩
          rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
          cases k with
          | zero =>
              exact False.elim (h0 (by simpa using hmEq))
          | succ l =>
              exact ⟨l + 1, by simpa using Nat.succ_pos l,
                by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmEq⟩
        · exact Or.inr ⟨⟨h0, h2⟩, hω⟩
    · intro hω
      rcases hω with hω | hω
      · rcases hω with hω | hω
        · exact ⟨1, Nat.succ_pos _, hω⟩
        · rcases hω with ⟨hω2, hfuture⟩
          rcases hfuture with ⟨m, hm, hmEq⟩
          exact ⟨1 + m, by simpa [Nat.add_comm] using Nat.succ_pos m,
            by simpa [Nat.add_assoc] using hmEq⟩
      · exact hω.2
  have hB0_disj_B2future : Disjoint B0 (B2 ∩ futureHit) := by
    refine Set.disjoint_left.2 ?_
    intro ω hω0 hω2
    have : (0 : ℕ) = 2 := hω0.symm.trans hω2.1
    omega
  have hmain_disj_bad : Disjoint (B0 ∪ (B2 ∩ futureHit)) (Bad ∩ hitEvent) := by
    refine Set.disjoint_left.2 ?_
    intro ω hωmain hωbad
    rcases hωmain with hω0 | hω2
    · exact hωbad.1.1 hω0
    · exact hωbad.1.2 hω2.1
  have hfuture_factor :
      μ1.real (B2 ∩ futureHit) = everHitsProbability P X 2 0 * μ1.real B2 := by
    have hB2_meas_generated :
        MeasurableSet[generatedFiltrationSpace X 1] B2 := by
      simpa [B2] using
        figure17_2_measurableSet_mem_of_le_generatedFiltration
          (X := X) (j := 1) (n := 1) le_rfl ({2} : Set ℕ)
    have hB2_sub : B2 ⊆ {ω | X 1 ω = 1 + 1} := by
      intro ω hω
      simpa using! hω
    simpa [μ1, B2, futureHit, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      figure17_2_measure_inter_prefix_futureHitZero_eq_mul
        (r := r) (P := P) (X := X) (z := 1) (start := 1) (A := B2) hB2_meas_generated hB2_sub
  have hμ_eq :
      μ1 hitEvent = μ1 B0 + μ1 (B2 ∩ futureHit) := by
    calc
      μ1 hitEvent = μ1 ((B0 ∪ (B2 ∩ futureHit)) ∪ (Bad ∩ hitEvent)) := by
        simpa using congrArg μ1 hdecomp
      _ = μ1 (B0 ∪ (B2 ∩ futureHit)) + μ1 (Bad ∩ hitEvent) := by
            rw [measure_union hmain_disj_bad]
            exact hBad_meas.inter hhitEvent_meas
      _ = μ1 (B0 ∪ (B2 ∩ futureHit)) := by rw [hBad_hit_zero, add_zero]
      _ = μ1 B0 + μ1 (B2 ∩ futureHit) := by
            rw [measure_union hB0_disj_B2future]
            exact hB2_meas.inter hfuture_meas
  have hμ_real :
      μ1.real hitEvent = μ1.real B0 + μ1.real (B2 ∩ futureHit) := by
    simpa [Measure.real_def, ENNReal.toReal_add, measure_ne_top _ _, measure_ne_top _ _] using
      congrArg ENNReal.toReal hμ_eq
  -- Proof comment: decompose the hit event by the first step, discard the null bad branch, and
  -- factor the surviving `1 → 2` branch through the restarted hit probability from `2`.
  calc
    everHitsProbability P X 1 0 = μ1.real hitEvent := by
      simpa [μ1, hitEvent] using (show everHitsProbability P X 1 0 =
        (P 1 : Measure Ω).real {ω | ∃ m : ℕ, 0 < m ∧ X m ω = 0} by
          rw [everHitsProbability_def])
    _ = μ1.real B0 + μ1.real (B2 ∩ futureHit) := hμ_real
    _ = (1 - (r : ENNReal)).toReal + (r : ENNReal).toReal * everHitsProbability P X 2 0 := by
          rw [hB0_mass, hfuture_factor, hB2_mass, mul_comm]

/-- From state `n + 2`, the eventual hit probability of `0` splits over
the left and right nearest-neighbor moves. -/
private theorem figure17_2_hitProbability_zero_step_succ
    (r : Set.Icc (0 : ENNReal) 1)
    [IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X]
    (n : ℕ) :
    everHitsProbability P X (n + 2) 0 =
      (1 - (r : ENNReal)).toReal * everHitsProbability P X (n + 1) 0 +
        (r : ENNReal).toReal * everHitsProbability P X (n + 3) 0 := by
  let μ : Measure Ω := P (n + 2)
  let hitEvent : Set Ω := {ω | ∃ m : ℕ, 0 < m ∧ X m ω = 0}
  let futureHit : Set Ω := {ω | ∃ m : ℕ, 0 < m ∧ X (1 + m) ω = 0}
  let Bleft : Set Ω := {ω | X 1 ω = n + 1}
  let Bright : Set Ω := {ω | X 1 ω = n + 3}
  let Bad : Set Ω := {ω | X 1 ω ≠ n + 1 ∧ X 1 ω ≠ n + 3}
  let hReal :
      IsMarkovProcessRealization
        (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X := inferInstance
  have hBleft_meas : MeasurableSet Bleft := by
    change MeasurableSet (X 1 ⁻¹' ({n + 1} : Set ℕ))
    exact hReal.measurable_process 1 (measurableSet_singleton (n + 1))
  have hBright_meas : MeasurableSet Bright := by
    change MeasurableSet (X 1 ⁻¹' ({n + 3} : Set ℕ))
    exact hReal.measurable_process 1 (measurableSet_singleton (n + 3))
  have hgood_prob : μ (Bleft ∪ Bright) = 1 := by
    calc
      μ (Bleft ∪ Bright) = μ Bleft + μ Bright := by
        rw [measure_union]
        · refine Set.disjoint_left.2 ?_
          intro ω hωl hωr
          have : n + 1 = n + 3 := hωl.symm.trans hωr
          omega
        · exact hBright_meas
      _ = transitionMatrix r (n + 2) (n + 1) +
            transitionMatrix r (n + 2) (n + 3) := by
            rw [figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) (n + 2) (n + 1),
              figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) (n + 2) (n + 3)]
      _ = 1 := by
            simpa [transitionMatrix, add_comm] using
              (tsub_add_cancel_of_le r.2.2 : (1 - (r : ENNReal)) + (r : ENNReal) = 1)
  have hBad_zero : μ Bad = 0 := by
    have hEq : Bad = (Bleft ∪ Bright)ᶜ := by
      ext ω
      simp [Bad, Bleft, Bright]
    rw [hEq]
    exact (prob_compl_eq_zero_iff (hBleft_meas.union hBright_meas)).2 hgood_prob
  have hfuture_meas : MeasurableSet futureHit := by
    change MeasurableSet {ω | ∃ m : ℕ, 0 < m ∧ X (1 + m) ω = 0}
    rw [← figure17_2_tailNoHitLocal_compl_eq_futureHit (X := X) 0 1]
    simpa using
      (figure17_2_measurableSet_tailNoHitLocal (r := r) (P := P) (X := X) 0 1).compl
  have hhitEvent_meas : MeasurableSet hitEvent := by
    simpa [hitEvent] using
      figure17_2_measurableSet_exists_positiveEq (r := r) (P := P) (X := X) 0
  have hBad_meas : MeasurableSet Bad := by
    have hEq : Bad = (Bleft ∪ Bright)ᶜ := by
      ext ω
      simp [Bad, Bleft, Bright]
    rw [hEq]
    exact (hBleft_meas.union hBright_meas).compl
  have hBad_hit_zero : μ (Bad ∩ hitEvent) = 0 := by
    refine measure_mono_null ?_ hBad_zero
    intro ω hω
    exact hω.1
  have hdecomp :
      hitEvent = ((Bleft ∩ futureHit) ∪ (Bright ∩ futureHit)) ∪ (Bad ∩ hitEvent) := by
    ext ω
    constructor
    · rintro hω
      by_cases hl : X 1 ω = n + 1
      · refine Or.inl (Or.inl ⟨hl, ?_⟩)
        rcases hω with ⟨m, hm, hmEq⟩
        rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
        cases k with
        | zero =>
            have hzero : X 1 ω = 0 := by simpa using hmEq
            have : n + 1 = 0 := hl.symm.trans hzero
            omega
        | succ l =>
            exact ⟨l + 1, by simpa using Nat.succ_pos l,
              by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmEq⟩
      · by_cases hr : X 1 ω = n + 3
        · refine Or.inl (Or.inr ⟨hr, ?_⟩)
          rcases hω with ⟨m, hm, hmEq⟩
          rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
          cases k with
        | zero =>
            have hzero : X 1 ω = 0 := by simpa using hmEq
            have : n + 3 = 0 := hr.symm.trans hzero
            omega
        | succ l =>
              exact ⟨l + 1, by simpa using Nat.succ_pos l,
                by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmEq⟩
        · exact Or.inr ⟨⟨hl, hr⟩, hω⟩
    · intro hω
      rcases hω with hω | hω
      · rcases hω with hω | hω
        · rcases hω with ⟨_, hfuture⟩
          rcases hfuture with ⟨m, hm, hmEq⟩
          exact ⟨1 + m, by simpa [Nat.add_comm] using Nat.succ_pos m,
            by simpa [Nat.add_assoc] using hmEq⟩
        · rcases hω with ⟨_, hfuture⟩
          rcases hfuture with ⟨m, hm, hmEq⟩
          exact ⟨1 + m, by simpa [Nat.add_comm] using Nat.succ_pos m,
            by simpa [Nat.add_assoc] using hmEq⟩
      · exact hω.2
  have hleft_disj_bright : Disjoint (Bleft ∩ futureHit) (Bright ∩ futureHit) := by
    refine Set.disjoint_left.2 ?_
    intro ω hωl hωr
    have hEq : n + 1 = n + 3 := hωl.1.symm.trans hωr.1
    omega
  have hmain_disj_bad :
      Disjoint ((Bleft ∩ futureHit) ∪ (Bright ∩ futureHit)) (Bad ∩ hitEvent) := by
    refine Set.disjoint_left.2 ?_
    intro ω hωmain hωbad
    rcases hωmain with hωl | hωr
    · exact hωbad.1.1 hωl.1
    · exact hωbad.1.2 hωr.1
  have hleft_factor :
      μ.real (Bleft ∩ futureHit) = everHitsProbability P X (n + 1) 0 * μ.real Bleft := by
    have hBleft_meas_generated :
        MeasurableSet[generatedFiltrationSpace X 1] Bleft := by
      simpa [Bleft] using
        figure17_2_measurableSet_mem_of_le_generatedFiltration
          (X := X) (j := 1) (n := 1) le_rfl ({n + 1} : Set ℕ)
    have hBleft_sub : Bleft ⊆ {ω | X 1 ω = n + 1} := by
      intro ω hω
      exact hω
    simpa [μ, Bleft, futureHit, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      figure17_2_measure_inter_prefix_futureHitZero_eq_mul
        (r := r) (P := P) (X := X) (z := n) (start := n + 2) (A := Bleft)
        hBleft_meas_generated hBleft_sub
  have hright_factor :
      μ.real (Bright ∩ futureHit) = everHitsProbability P X (n + 3) 0 * μ.real Bright := by
    have hBright_meas_generated :
        MeasurableSet[generatedFiltrationSpace X 1] Bright := by
      simpa [Bright] using
        figure17_2_measurableSet_mem_of_le_generatedFiltration
          (X := X) (j := 1) (n := 1) le_rfl ({n + 3} : Set ℕ)
    have hBright_sub : Bright ⊆ {ω | X 1 ω = n + 2 + 1} := by
      intro ω hω
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using! hω
    simpa [μ, Bright, futureHit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      figure17_2_measure_inter_prefix_futureHitZero_eq_mul
        (r := r) (P := P) (X := X) (z := n + 2) (start := n + 2) (A := Bright)
        hBright_meas_generated hBright_sub
  have hμ_eq :
      μ hitEvent = μ (Bleft ∩ futureHit) + μ (Bright ∩ futureHit) := by
    calc
      μ hitEvent = μ (((Bleft ∩ futureHit) ∪ (Bright ∩ futureHit)) ∪ (Bad ∩ hitEvent)) := by
        simpa using congrArg μ hdecomp
      _ = μ ((Bleft ∩ futureHit) ∪ (Bright ∩ futureHit)) + μ (Bad ∩ hitEvent) := by
            rw [measure_union hmain_disj_bad]
            exact hBad_meas.inter hhitEvent_meas
      _ = μ ((Bleft ∩ futureHit) ∪ (Bright ∩ futureHit)) := by rw [hBad_hit_zero, add_zero]
      _ = μ (Bleft ∩ futureHit) + μ (Bright ∩ futureHit) := by
            rw [measure_union hleft_disj_bright]
            exact hBright_meas.inter hfuture_meas
  have hμ_real :
      μ.real hitEvent = μ.real (Bleft ∩ futureHit) + μ.real (Bright ∩ futureHit) := by
    simpa [Measure.real_def, ENNReal.toReal_add, measure_ne_top _ _, measure_ne_top _ _] using
      congrArg ENNReal.toReal hμ_eq
  have hBleft_mass :
      μ.real Bleft = (1 - (r : ENNReal)).toReal := by
    simpa [μ, Bleft, Measure.real_def, transitionMatrix] using
      congrArg ENNReal.toReal
        (figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) (n + 2) (n + 1))
  have hBright_mass :
      μ.real Bright = (r : ENNReal).toReal := by
    simpa [μ, Bright, Measure.real_def, transitionMatrix] using
      congrArg ENNReal.toReal
        (figure17_2_timeOne_stateEvent (r := r) (P := P) (X := X) (n + 2) (n + 3))
  -- Proof comment: only the left and right nearest-neighbor branches carry positive time-`1`
  -- mass, and each branch restarts the same eventual-hit problem from the reached state.
  calc
    everHitsProbability P X (n + 2) 0 = μ.real hitEvent := by
      simpa [μ, hitEvent] using (show everHitsProbability P X (n + 2) 0 =
        (P (n + 2) : Measure Ω).real {ω | ∃ m : ℕ, 0 < m ∧ X m ω = 0} by
          rw [everHitsProbability_def])
    _ = μ.real (Bleft ∩ futureHit) + μ.real (Bright ∩ futureHit) := hμ_real
    _ = everHitsProbability P X (n + 1) 0 * (1 - (r : ENNReal)).toReal +
          everHitsProbability P X (n + 3) 0 * (r : ENNReal).toReal := by
            rw [hleft_factor, hright_factor, hBleft_mass, hBright_mass]
    _ = (1 - (r : ENNReal)).toReal * everHitsProbability P X (n + 1) 0 +
          (r : ENNReal).toReal * everHitsProbability P X (n + 3) 0 := by
            ring

/-- Geometric stationary weights for the reflected walk, with weight `1 - r` at zero and
weight `(r / (1 - r)) ^ n` at state `n + 1`. -/
@[expose] def invariantWeights (r : Set.Icc (0 : ENNReal) 1) : ℕ → ℝ≥0∞
  | 0 => 1 - (r : ENNReal)
  | n + 1 => ((r : ENNReal) / (1 - (r : ENNReal))) ^ n

/-- In the left-drift regime, the geometric ratio
`r / (1 - r)` is strictly smaller than `1`. -/
private theorem figure17_2InvariantRatio_lt_one
    (hrhalf : (r : ENNReal) < 1 / 2) :
    (r : ENNReal) / (1 - (r : ENNReal)) < 1 := by
  have hr1 : (r : ENNReal) < 1 := lt_trans hrhalf (by norm_num)
  have hden_ne_zero : 1 - (r : ENNReal) ≠ 0 := ne_of_gt (tsub_pos_of_lt hr1)
  have hden_ne_top : 1 - (r : ENNReal) ≠ ⊤ := by
    exact ne_of_lt (lt_top_of_lt (b := 2) (tsub_le_self.trans_lt (by simp)))
  have hhalf_eq : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 2 by norm_num)]
    norm_num
  have hhalf : (1 / 2 : ENNReal) + 1 / 2 = 1 := by
    calc
      (1 / 2 : ENNReal) + 1 / 2
          = ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) := by
              rw [hhalf_eq]
      _ = ENNReal.ofReal (1 : ℝ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            norm_num
      _ = 1 := by norm_num
  have hhalf_sub : 1 - (1 / 2 : ENNReal) = 1 / 2 := by
    exact
      ENNReal.eq_sub_of_add_eq (a := (1 / 2 : ENNReal)) (c := (1 / 2 : ENNReal)) (b := 1)
        (by simp) hhalf |>.symm
  have hhalf_le : (1 / 2 : ENNReal) ≤ 1 - (r : ENNReal) := by
    calc
      (1 / 2 : ENNReal) = 1 - (1 / 2 : ENNReal) := hhalf_sub.symm
      _ ≤ 1 - (r : ENNReal) := by
            exact tsub_le_tsub_left (le_of_lt hrhalf) 1
  have hlt : (r : ENNReal) < 1 - (r : ENNReal) := by
    exact lt_of_lt_of_le hrhalf hhalf_le
  -- Proof comment: once `r < 1 - r`, the quotient inequality is a direct `div_lt_iff` rewrite.
  rw [ENNReal.div_lt_iff (Or.inl hden_ne_zero) (Or.inl hden_ne_top)]
  simpa using hlt

/-- The left-drift invariant-mass series has strictly positive total
mass. -/
private theorem figure17_2InvariantMass_tsum_ne_zero
    (hrhalf : (r : ENNReal) < 1 / 2) :
    (∑' n : ℕ, invariantWeights r n) ≠ 0 := by
  have hr1 : (r : ENNReal) < 1 := lt_trans hrhalf (by norm_num)
  have hmass0_pos : 0 < invariantWeights r 0 := by
    simpa [invariantWeights] using tsub_pos_of_lt hr1
  have hmass0_le :
      invariantWeights r 0 ≤ ∑' n : ℕ, invariantWeights r n := by
    exact ENNReal.le_tsum 0
  -- Proof comment: the boundary term `n = 0` is already strictly positive, so the full series
  -- cannot vanish.
  exact ne_of_gt (lt_of_lt_of_le hmass0_pos hmass0_le)

/-- The left-drift invariant-mass series is finite. -/
private theorem figure17_2InvariantMass_tsum_ne_top
    (hrhalf : (r : ENNReal) < 1 / 2) :
    (∑' n : ℕ, invariantWeights r n) ≠ ⊤ := by
  let q : ENNReal := (r : ENNReal) / (1 - (r : ENNReal))
  have hq_lt_one : q < 1 := figure17_2InvariantRatio_lt_one (r := r) hrhalf
  have htail_ne_top : (∑' n : ℕ, q ^ n) ≠ ⊤ :=
    ((tsum_geometric_lt_top).2 hq_lt_one).ne
  -- Proof comment: split off the boundary mass `1 - r`; the remaining series is geometric with
  -- ratio `q = r / (1 - r) < 1`.
  rw [tsum_eq_zero_add' ENNReal.summable]
  have htail :
      (∑' b : ℕ, invariantWeights r (b + 1)) = ∑' n : ℕ, q ^ n := by
    simp [invariantWeights, q]
  rw [htail]
  exact ENNReal.add_ne_top.2 ⟨by simp [invariantWeights], htail_ne_top⟩

/-- The normalized geometric mass profile gives a probability mass
function on `ℕ` in the left-drift regime. -/
private def figure17_2InvariantPMF (r : Set.Icc (0 : ENNReal) 1)
    (hrhalf : (r : ENNReal) < 1 / 2) : PMF ℕ :=
  PMF.normalize (invariantWeights r)
    (figure17_2InvariantMass_tsum_ne_zero (r := r) hrhalf)
    (figure17_2InvariantMass_tsum_ne_top (r := r) hrhalf)

/-- For `r < 1 / 2`, normalizing the geometric weights gives a probability measure on the
reflected walk’s state space. -/
def invariantDistribution (r : Set.Icc (0 : ENNReal) 1)
    (hrhalf : (r : ENNReal) < 1 / 2) : ProbabilityMeasure ℕ :=
  ⟨(figure17_2InvariantPMF r hrhalf).toMeasure, inferInstance⟩

/-- For `r < 1 / 2`, the stationary probability of state `n` is its geometric weight divided by
the sum of the weights. -/
theorem invariantDistribution_apply_singleton
    (hrhalf : (r : ENNReal) < 1 / 2) (n : ℕ) :
    (invariantDistribution r hrhalf : Measure ℕ) ({n} : Set ℕ) =
      invariantWeights r n * (∑' k : ℕ, invariantWeights r k)⁻¹ := by
  -- Proof comment: the invariant distribution is the measure of the normalized PMF, so singleton
  -- masses are exactly the normalized weights.
  change (figure17_2InvariantPMF r hrhalf).toMeasure ({n} : Set ℕ) =
    invariantWeights r n * (∑' k : ℕ, invariantWeights r k)⁻¹
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  simp [figure17_2InvariantPMF, PMF.normalize_apply]

/-- The geometric invariant masses satisfy the boundary balance at
state `0`. -/
private theorem figure17_2InvariantMass_balance_zero :
    invariantWeights r 1 * (1 - (r : ENNReal)) =
      invariantWeights r 0 := by
  -- Proof comment: the mass at `1` is `1`, so the left jump from `1` back to `0` reproduces the
  -- boundary mass `1 - r`.
  simp [invariantWeights]

/-- The geometric invariant masses satisfy the boundary balance at
state `1`. -/
private theorem figure17_2InvariantMass_balance_one
    (hrhalf : (r : ENNReal) < 1 / 2) :
    invariantWeights r 0 +
        invariantWeights r 2 * (1 - (r : ENNReal)) =
      invariantWeights r 1 := by
  let q : ENNReal := (r : ENNReal) / (1 - (r : ENNReal))
  have hr1 : (r : ENNReal) < 1 := lt_trans hrhalf (by norm_num)
  have hqmul : q * (1 - (r : ENNReal)) = (r : ENNReal) := by
    -- Proof comment: the geometric ratio was chosen exactly so that multiplying by the left-jump
    -- probability recovers the right-jump weight `r`.
    have hden0 : 1 - (r : ENNReal) ≠ 0 := ne_of_gt (tsub_pos_of_lt hr1)
    dsimp [q]
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hden0 (by simp [hden0]), mul_one]
  calc
    invariantWeights r 0 + invariantWeights r 2 * (1 - (r : ENNReal))
      = (1 - (r : ENNReal)) + q * (1 - (r : ENNReal)) := by
          simp [invariantWeights, q]
    _ = (1 - (r : ENNReal)) + (r : ENNReal) := by rw [hqmul]
    _ = 1 := by simpa using tsub_add_cancel_of_le r.2.2
    _ = invariantWeights r 1 := by simp [invariantWeights]

/-- The geometric invariant masses satisfy the interior two-neighbor
balance equations. -/
private theorem figure17_2InvariantMass_balance_succ_succ
    (hrhalf : (r : ENNReal) < 1 / 2) (n : ℕ) :
    invariantWeights r (n + 1) * (r : ENNReal) +
        invariantWeights r (n + 3) * (1 - (r : ENNReal)) =
      invariantWeights r (n + 2) := by
  let q : ENNReal := (r : ENNReal) / (1 - (r : ENNReal))
  have hr1 : (r : ENNReal) < 1 := lt_trans hrhalf (by norm_num)
  have hden0 : 1 - (r : ENNReal) ≠ 0 := ne_of_gt (tsub_pos_of_lt hr1)
  have hqmul : q * (1 - (r : ENNReal)) = (r : ENNReal) := by
    -- Proof comment: multiplying the geometric ratio by the left-jump weight recovers `r`.
    dsimp [q]
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hden0 (by simp [hden0]), mul_one]
  have hqsum : (r : ENNReal) + q * (r : ENNReal) = q := by
    calc
      (r : ENNReal) + q * (r : ENNReal)
        = q * (1 - (r : ENNReal)) + q * (r : ENNReal) := by rw [hqmul]
      _ = q * ((1 - (r : ENNReal)) + (r : ENNReal)) := by rw [mul_add]
      _ = q := by rw [tsub_add_cancel_of_le r.2.2, mul_one]
  -- Proof comment: factor out the common power `q ^ n` and use the relation
  -- `q = r + q * r`, which is equivalent to `q * (1 - r) = r`.
  calc
    invariantWeights r (n + 1) * (r : ENNReal) +
        invariantWeights r (n + 3) * (1 - (r : ENNReal))
      = q ^ n * (r : ENNReal) + q ^ (n + 2) * (1 - (r : ENNReal)) := by
          simp [invariantWeights, q]
    _ = q ^ n * (r : ENNReal) + q ^ (n + 1) * (q * (1 - (r : ENNReal))) := by
          simp [pow_succ', mul_assoc, mul_left_comm, mul_comm]
    _ = q ^ n * (r : ENNReal) + q ^ (n + 1) * (r : ENNReal) := by
          rw [hqmul]
    _ = q ^ n * (r : ENNReal) + q ^ n * (q * (r : ENNReal)) := by
          rw [pow_succ']
          ac_rfl
    _ = q ^ n * ((r : ENNReal) + q * (r : ENNReal)) := by
          rw [← mul_add]
    _ = q ^ (n + 1) := by
          rw [hqsum, pow_succ']
          ac_rfl
    _ = invariantWeights r (n + 2) := by
          simp [invariantWeights, q]

/-- The raw weighted counting measure with density
`invariantWeights r` has the expected singleton masses. -/
private theorem figure17_2InvariantRawMeasure_apply_singleton
    (n : ℕ) :
    (Measure.count.withDensity (invariantWeights r)) ({n} : Set ℕ) =
      invariantWeights r n := by
  -- Proof comment: on the discrete state space `ℕ`, the weighted counting measure integrates the
  -- singleton indicator down to the single density value at `n`.
  rw [withDensity_apply _ (measurableSet_singleton n),
    ← lintegral_indicator (measurableSet_singleton n), lintegral_count]
  simp

/-- Scalar multiples of invariant measures stay invariant for the
the reflected walk kernel. -/
private theorem figure17_2_kernelInvariant_smul
    {μ : Measure ℕ}
    (hμ : Kernel.Invariant (discreteMatrixKernel (transitionMatrix r)) μ)
    (a : ℝ≥0∞) :
    Kernel.Invariant (discreteMatrixKernel (transitionMatrix r)) (a • μ) := by
  -- Proof comment: composing a scalar multiple with the kernel factors the scalar outside the
  -- bind, so invariance survives scaling.
  simpa [Kernel.Invariant, Measure.comp_smul] using
    congrArg (fun ν : Measure ℕ ↦ a • ν) hμ.def

/-- The only incoming edge to state `0` in the reflected walk is the left jump
from state `1`. -/
private theorem figure17_2TransitionMatrix_apply_zero
    (y : ℕ) :
    transitionMatrix r y 0 =
      if y = 1 then 1 - (r : ENNReal) else 0 := by
  cases y with
  | zero =>
      -- Proof comment: state `0` jumps deterministically to `1`, so it sends no mass back to `0`.
      simp [transitionMatrix]
  | succ n =>
      cases n with
      | zero =>
          -- Proof comment: state `1` is the unique predecessor of `0`.
          simp [transitionMatrix]
      | succ k =>
          -- Proof comment: no state `k + 2 ≥ 2` can reach `0` in one step.
          simp [transitionMatrix]

/-- The only incoming edges to state `1` in the reflected walk are the
deterministic jump from `0` and the left jump from `2`. -/
private theorem figure17_2TransitionMatrix_apply_one
    (y : ℕ) :
    transitionMatrix r y 1 =
      if y = 0 then 1 else if y = 2 then 1 - (r : ENNReal) else 0 := by
  cases y with
  | zero =>
      -- Proof comment: state `0` reaches `1` with probability `1`.
      simp [transitionMatrix]
  | succ n =>
      cases n with
      | zero =>
          -- Proof comment: state `1` has no self-loop.
          simp [transitionMatrix]
      | succ k =>
          cases k with
          | zero =>
              -- Proof comment: state `2` reaches `1` by its left jump.
              simp [transitionMatrix]
          | succ l =>
              -- Proof comment: all states `≥ 3` miss `1` in one step.
              simp [transitionMatrix]

/-- The only incoming edges to state `n + 2` in the reflected walk are the
right jump from `n + 1` and the left jump from `n + 3`. -/
private theorem figure17_2TransitionMatrix_apply_succ_succ
    (y n : ℕ) :
    transitionMatrix r y (n + 2) =
      if y = n + 1 then (r : ENNReal) else if y = n + 3 then 1 - (r : ENNReal) else 0 := by
  cases y with
  | zero =>
      -- Proof comment: state `0` can only jump to `1`, so it never reaches `n + 2 ≥ 2`.
      simp [transitionMatrix]
  | succ m =>
      by_cases hm : m = n
      · -- Proof comment: `m = n` means `y = n + 1`, so only the right-jump branch survives.
        subst hm
        simp [transitionMatrix]
      · by_cases hm' : m = n + 2
        · -- Proof comment: `m = n + 2` means `y = n + 3`, so only the left-jump branch survives.
          subst hm'
          simp [transitionMatrix]
        · -- Proof comment: all other predecessors miss `n + 2` in one step.
          rw [transitionMatrix]
          by_cases hnm : n = m
          · exact (hm hnm.symm).elim
          · by_cases hnm2 : n + 2 = m
            · exact (hm' hnm2.symm).elim
            · have hmn : m ≠ n := fun h => hnm h.symm
              have hmn2 : m ≠ n + 2 := fun h => hnm2 h.symm
              simp [hnm, hnm2, hmn, hmn2]

/-- The raw weighted counting measure with density
`invariantWeights r` is invariant in the left-drift regime. -/
private theorem figure17_2InvariantRawMeasure_isInvariant
    (hrhalf : (r : ENNReal) < 1 / 2) :
    Kernel.Invariant (discreteMatrixKernel (transitionMatrix r))
      (Measure.count.withDensity (invariantWeights r)) := by
  rw [discreteMatrixKernel_invariant_iff]
  intro x
  cases x with
  | zero =>
      -- Proof comment: only the left jump from state `1` contributes to the incoming mass at `0`.
      calc
        ∑' y : ℕ,
            (Measure.count.withDensity (invariantWeights r)) ({y} : Set ℕ) *
              transitionMatrix r y 0
          = ∑' y : ℕ, invariantWeights r y * transitionMatrix r y 0 := by
              congr with y
              rw [figure17_2InvariantRawMeasure_apply_singleton (r := r) y]
        _ = ∑' y : ℕ,
              invariantWeights r y *
                (if y = 1 then 1 - (r : ENNReal) else 0) := by
              congr with y
              rw [figure17_2TransitionMatrix_apply_zero (r := r) y]
        _ = invariantWeights r 1 * (1 - (r : ENNReal)) := by
              rw [ENNReal.tsum_eq_add_tsum_ite 1]
              have htail :
                  (∑' x : ℕ,
                    if x = 1 then 0
                    else invariantWeights r x * if x = 1 then 1 - (r : ENNReal) else 0)
                    = 0 := by
                refine ENNReal.tsum_eq_zero.2 ?_
                intro x
                by_cases hx : x = 1
                · simp [hx]
                · simp [hx]
              simp only [ite_eq_left rfl]
              have hcollapse :=
                congrArg
                  (fun t : ENNReal ↦ invariantWeights r 1 * (1 - (r : ENNReal)) + t)
                  htail
              simpa using hcollapse
        _ = invariantWeights r 0 := figure17_2InvariantMass_balance_zero (r := r)
        _ = (Measure.count.withDensity (invariantWeights r)) ({0} : Set ℕ) := by
              rw [figure17_2InvariantRawMeasure_apply_singleton (r := r) 0]
  | succ x =>
      cases x with
      | zero =>
          -- Proof comment: the incoming mass at `1` splits into the deterministic jump from `0`
          -- and the left jump from `2`.
          calc
            ∑' y : ℕ,
                (Measure.count.withDensity (invariantWeights r)) ({y} : Set ℕ) *
                  transitionMatrix r y 1
              = ∑' y : ℕ, invariantWeights r y * transitionMatrix r y 1 := by
                  congr with y
                  rw [figure17_2InvariantRawMeasure_apply_singleton (r := r) y]
            _ = ∑' y : ℕ,
                  invariantWeights r y *
                    (if y = 0 then 1 else if y = 2 then 1 - (r : ENNReal) else 0) := by
                  congr with y
                  rw [figure17_2TransitionMatrix_apply_one (r := r) y]
            _ = invariantWeights r 0 +
                  invariantWeights r 2 * (1 - (r : ENNReal)) := by
                  rw [ENNReal.tsum_eq_add_tsum_ite 0, ENNReal.tsum_eq_add_tsum_ite 2]
                  have htail :
                      (∑' x : ℕ,
                        if x = 2 then 0
                        else
                          if x = 0 then 0
                          else
                            invariantWeights r x *
                              if x = 0 then 1 else if x = 2 then 1 - (r : ENNReal) else 0) =
                        0 := by
                    refine ENNReal.tsum_eq_zero.2 ?_
                    intro x
                    by_cases hx2 : x = 2
                    · simp [hx2]
                    · by_cases hx0 : x = 0
                      · simp [hx2, hx0]
                      · simp [hx2, hx0]
                  simp
                  have hcollapse :=
                    congrArg
                      (fun t : ENNReal ↦
                        invariantWeights r 0 +
                          (invariantWeights r 2 * (1 - (r : ENNReal)) + t))
                      htail
                  simpa [add_assoc] using hcollapse
            _ = invariantWeights r 1 := figure17_2InvariantMass_balance_one (r := r) hrhalf
            _ = (Measure.count.withDensity (invariantWeights r)) ({1} : Set ℕ) := by
                  rw [figure17_2InvariantRawMeasure_apply_singleton (r := r) 1]
      | succ n =>
          -- Proof comment: for interior states `n + 2`, only the right jump from `n + 1` and the
          -- left jump from `n + 3` contribute.
          calc
            ∑' y : ℕ,
                (Measure.count.withDensity (invariantWeights r)) ({y} : Set ℕ) *
                  transitionMatrix r y (n + 2)
              = ∑' y : ℕ,
                  invariantWeights r y * transitionMatrix r y (n + 2) := by
                  congr with y
                  rw [figure17_2InvariantRawMeasure_apply_singleton (r := r) y]
            _ = ∑' y : ℕ,
                  invariantWeights r y *
                    (if y = n + 1 then (r : ENNReal)
                      else if y = n + 3 then 1 - (r : ENNReal) else 0) := by
                  congr with y
                  rw [figure17_2TransitionMatrix_apply_succ_succ (r := r) y n]
            _ = invariantWeights r (n + 1) * (r : ENNReal) +
                  invariantWeights r (n + 3) * (1 - (r : ENNReal)) := by
                  rw [ENNReal.tsum_eq_add_tsum_ite (n + 1), ENNReal.tsum_eq_add_tsum_ite (n + 3)]
                  have htail :
                      (∑' x : ℕ,
                        if x = n + 3 then 0
                        else
                          if x = n + 1 then 0
                          else
                            invariantWeights r x *
                              if x = n + 1 then (r : ENNReal)
                              else if x = n + 3 then 1 - (r : ENNReal) else 0) = 0 := by
                    refine ENNReal.tsum_eq_zero.2 ?_
                    intro x
                    by_cases hx3 : x = n + 3
                    · simp [hx3]
                    · by_cases hx1 : x = n + 1
                      · simp [hx3, hx1]
                      · simp [hx3, hx1]
                  simp
                  have hcollapse :=
                    congrArg
                      (fun t : ENNReal ↦
                        invariantWeights r (n + 1) * (r : ENNReal) +
                          (invariantWeights r (n + 3) * (1 - (r : ENNReal)) + t))
                      htail
                  simpa [add_assoc] using hcollapse
            _ = invariantWeights r (n + 2) :=
                figure17_2InvariantMass_balance_succ_succ (r := r) hrhalf n
            _ = (Measure.count.withDensity (invariantWeights r)) ({n + 2} : Set ℕ) := by
                  rw [figure17_2InvariantRawMeasure_apply_singleton (r := r) (n + 2)]

/-- The normalized invariant distribution is a scalar multiple of the
raw weighted counting measure. -/
private theorem figure17_2InvariantDistribution_eq_smul_rawMeasure
    (hrhalf : (r : ENNReal) < 1 / 2) :
    (invariantDistribution r hrhalf : Measure ℕ) =
      (∑' k : ℕ, invariantWeights r k)⁻¹ •
        Measure.count.withDensity (invariantWeights r) := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  -- Proof comment: both measures have the same singleton masses, namely the raw geometric mass
  -- profile scaled by the common normalization factor.
  calc
    (invariantDistribution r hrhalf : Measure ℕ) ({n} : Set ℕ)
      = invariantWeights r n * (∑' k : ℕ, invariantWeights r k)⁻¹ := by
          rw [invariantDistribution_apply_singleton (r := r) hrhalf n]
    _ =
        ((∑' k : ℕ, invariantWeights r k)⁻¹ •
          Measure.count.withDensity (invariantWeights r)) ({n} : Set ℕ) := by
            rw [Measure.smul_apply, figure17_2InvariantRawMeasure_apply_singleton]
            simp [smul_eq_mul, mul_comm]

/-- For `r < 1 / 2`, the normalized geometric distribution is invariant under the
reflected walk’s transition kernel. -/
theorem invariantDistribution_isInvariant
    (hrhalf : (r : ENNReal) < 1 / 2) :
    Kernel.Invariant (discreteMatrixKernel (transitionMatrix r))
      (invariantDistribution r hrhalf : Measure ℕ) := by
  -- Normalization preserves invariance by scalar multiplication.
  rw [figure17_2InvariantDistribution_eq_smul_rawMeasure (r := r) hrhalf]
  exact
    figure17_2_kernelInvariant_smul (r := r)
      (figure17_2InvariantRawMeasure_isInvariant (r := r) hrhalf)
      ((∑' k : ℕ, invariantWeights r k)⁻¹)

/-- In the left-drift regime, the normalized geometric invariant
distribution charges the singleton `{0}` positively. -/
private theorem figure17_2_existsInvariantDistribution_zeroMass_pos_of_lt_half
    (hr0 : 0 < (r : ENNReal)) (hrhalf : (r : ENNReal) < 1 / 2) :
    ∃ π : ProbabilityMeasure ℕ,
      Kernel.Invariant (discreteMatrixKernel (transitionMatrix r))
        (π : Measure ℕ) ∧
      0 < (π : Measure ℕ) ({0} : Set ℕ) := by
  let c : ENNReal := (∑' k : ℕ, invariantWeights r k)⁻¹
  have hr1 : (r : ENNReal) < 1 := lt_trans hrhalf (by norm_num)
  have hmass0_pos : 0 < invariantWeights r 0 := by
    simpa [invariantWeights] using tsub_pos_of_lt hr1
  have hc_ne_zero : c ≠ 0 := by
    simpa [c] using
      (ENNReal.inv_ne_zero.2 (figure17_2InvariantMass_tsum_ne_top (r := r) hrhalf))
  refine ⟨invariantDistribution r hrhalf,
    invariantDistribution_isInvariant (r := r) hrhalf, ?_⟩
  -- Proof comment: the normalized geometric invariant distribution assigns strictly positive mass
  -- to `{0}` because the raw boundary weight `1 - r` is positive and the normalization factor is
  -- nonzero.
  calc
    0 < invariantWeights r 0 * c := ENNReal.mul_pos hmass0_pos.ne' hc_ne_zero
    _ = ((invariantDistribution r hrhalf : Measure ℕ) ({0} : Set ℕ)) := by
          simpa [c] using
            (invariantDistribution_apply_singleton (r := r) hrhalf 0).symm

/-- At the critical parameter `r = 1 / 2`, the singleton balance at
state `1` reduces to the two incoming neighbors `0` and `2`. -/
private theorem figure17_2_invariantBalance_one_half
    (hr : (r : ENNReal) = 1 / 2) (π : ProbabilityMeasure ℕ)
    (hπ : Kernel.Invariant (discreteMatrixKernel (transitionMatrix r))
      (π : Measure ℕ)) :
    (π : Measure ℕ) ({0} : Set ℕ) +
        (π : Measure ℕ) ({2} : Set ℕ) * (1 / 2 : ENNReal) =
      (π : Measure ℕ) ({1} : Set ℕ) := by
  -- Proof comment: rewrite the singleton balance at `1` so only the deterministic jump from `0`
  -- and the left jump from `2` remain.
  calc
    (π : Measure ℕ) ({0} : Set ℕ) +
        (π : Measure ℕ) ({2} : Set ℕ) * (1 / 2 : ENNReal)
      = ∑' y : ℕ, (π : Measure ℕ) ({y} : Set ℕ) *
          (if y = 0 then 1 else if y = 2 then 1 / 2 else 0) := by
            rw [ENNReal.tsum_eq_add_tsum_ite 0, ENNReal.tsum_eq_add_tsum_ite 2]
            have htail :
                (∑' x : ℕ,
                  if x = 2 then 0
                  else
                    if x = 0 then 0
                    else
                      (π : Measure ℕ) ({x} : Set ℕ) *
                        (if x = 0 then (1 : ENNReal) else if x = 2 then 1 / 2 else 0)) = 0 := by
              refine ENNReal.tsum_eq_zero.2 ?_
              intro x
              by_cases hx2 : x = 2
              · simp [hx2]
              · by_cases hx0 : x = 0
                · simp [hx2, hx0]
                · simp [hx2, hx0]
            simp
            have hcollapse :=
              congrArg
                (fun t : ENNReal ↦
                  (π : Measure ℕ) ({0} : Set ℕ) +
                    ((π : Measure ℕ) ({2} : Set ℕ) * (1 / 2 : ENNReal) + t))
                htail
            simpa [add_assoc] using hcollapse.symm
    _ = ∑' y : ℕ, (π : Measure ℕ) ({y} : Set ℕ) * transitionMatrix r y 1 := by
          congr with y
          rw [figure17_2TransitionMatrix_apply_one (r := r) y]
          simp [hr]
    _ = (π : Measure ℕ) ({1} : Set ℕ) :=
          (discreteMatrixKernel_invariant_iff (transitionMatrix r) π).mp hπ 1

/-- At the critical parameter `r = 1 / 2`, the singleton balance at an
interior state `m + 2` reduces to the two incoming neighbors `m + 1` and `m + 3`. -/
private theorem figure17_2_invariantBalance_succ_half
    (hr : (r : ENNReal) = 1 / 2) (π : ProbabilityMeasure ℕ)
    (hπ : Kernel.Invariant (discreteMatrixKernel (transitionMatrix r))
      (π : Measure ℕ)) (m : ℕ) :
    (π : Measure ℕ) ({m + 1} : Set ℕ) * (1 / 2 : ENNReal) +
        (π : Measure ℕ) ({m + 3} : Set ℕ) * (1 / 2 : ENNReal) =
      (π : Measure ℕ) ({m + 2} : Set ℕ) := by
  -- Proof comment: rewrite the singleton balance at `m + 2` so only its two nearest neighbors
  -- contribute.
  calc
    (π : Measure ℕ) ({m + 1} : Set ℕ) * (1 / 2 : ENNReal) +
        (π : Measure ℕ) ({m + 3} : Set ℕ) * (1 / 2 : ENNReal)
      = ∑' y : ℕ, (π : Measure ℕ) ({y} : Set ℕ) *
          (if y = m + 1 then 1 / 2 else if y = m + 3 then 1 / 2 else 0) := by
            rw [ENNReal.tsum_eq_add_tsum_ite (m + 1), ENNReal.tsum_eq_add_tsum_ite (m + 3)]
            have htail :
                (∑' x : ℕ,
                  if x = m + 3 then 0
                  else
                    if x = m + 1 then 0
                    else
                      (π : Measure ℕ) ({x} : Set ℕ) *
                        (if x = m + 1 then (1 / 2 : ENNReal)
                          else if x = m + 3 then 1 / 2 else 0)) = 0 := by
              refine ENNReal.tsum_eq_zero.2 ?_
              intro x
              by_cases hx3 : x = m + 3
              · simp [hx3]
              · by_cases hx1 : x = m + 1
                · simp [hx3, hx1]
                · simp [hx3, hx1]
            simp
            have hcollapse :=
              congrArg
                (fun t : ENNReal ↦
                  (π : Measure ℕ) ({m + 1} : Set ℕ) * (1 / 2 : ENNReal) +
                    ((π : Measure ℕ) ({m + 3} : Set ℕ) * (1 / 2 : ENNReal) + t))
                htail
            simpa [add_assoc] using hcollapse.symm
    _ = ∑' y : ℕ, (π : Measure ℕ) ({y} : Set ℕ) * transitionMatrix r y (m + 2) := by
          congr with y
          rw [figure17_2TransitionMatrix_apply_succ_succ (r := r) y m]
          simp [hr]
    _ = (π : Measure ℕ) ({m + 2} : Set ℕ) :=
          (discreteMatrixKernel_invariant_iff (transitionMatrix r) π).mp hπ (m + 2)

/-- At the critical parameter `r = 1 / 2`, the singleton balance at
state `0` reduces to the unique incoming neighbor `1`. -/
private theorem figure17_2_invariantBalance_zero_half
    (hr : (r : ENNReal) = 1 / 2) (π : ProbabilityMeasure ℕ)
    (hπ : Kernel.Invariant (discreteMatrixKernel (transitionMatrix r))
      (π : Measure ℕ)) :
    (π : Measure ℕ) ({1} : Set ℕ) * (1 / 2 : ENNReal) =
      (π : Measure ℕ) ({0} : Set ℕ) := by
  -- Proof comment: rewrite the singleton balance at `0` so only the left jump from `1`
  -- contributes.
  calc
    (π : Measure ℕ) ({1} : Set ℕ) * (1 / 2 : ENNReal)
      = ∑' y : ℕ, (π : Measure ℕ) ({y} : Set ℕ) *
          (if y = 1 then 1 / 2 else 0) := by
            rw [ENNReal.tsum_eq_add_tsum_ite 1]
            have htail :
                (∑' x : ℕ,
                  if x = 1 then 0
                  else
                    (π : Measure ℕ) ({x} : Set ℕ) * (if x = 1 then (1 / 2 : ENNReal) else 0)) =
                  0 := by
              refine ENNReal.tsum_eq_zero.2 ?_
              intro x
              by_cases hx : x = 1
              · simp [hx]
              · simp [hx]
            simp only [ite_eq_left rfl]
            have hcollapse :=
              congrArg
                (fun t : ENNReal ↦ (π : Measure ℕ) ({1} : Set ℕ) * (1 / 2 : ENNReal) + t)
                htail
            simpa using hcollapse.symm
    _ = ∑' y : ℕ, (π : Measure ℕ) ({y} : Set ℕ) * transitionMatrix r y 0 := by
          congr with y
          rw [figure17_2TransitionMatrix_apply_zero (r := r) y]
          simp [hr]
    _ = (π : Measure ℕ) ({0} : Set ℕ) :=
          (discreteMatrixKernel_invariant_iff (transitionMatrix r) π).mp hπ 0

/-- At the critical parameter `r = 1 / 2`, every invariant probability
measure for the the reflected walk kernel has zero singleton mass at every state. -/
private theorem figure17_2_invariantDistribution_singleton_eq_zero_of_eq_half
    (hr : (r : ENNReal) = 1 / 2) (π : ProbabilityMeasure ℕ)
    (hπ : Kernel.Invariant (discreteMatrixKernel (transitionMatrix r))
      (π : Measure ℕ)) (n : ℕ) :
    (π : Measure ℕ) ({n} : Set ℕ) = 0 := by
  let mass : ℕ → ENNReal := fun k ↦ (π : Measure ℕ) ({k} : Set ℕ)
  have hmass_ne_top : ∀ k : ℕ, mass k ≠ ⊤ := by
    intro k
    exact measure_ne_top (π : Measure ℕ) ({k} : Set ℕ)
  have hzero :
      mass 1 * (1 / 2 : ENNReal) = mass 0 :=
    figure17_2_invariantBalance_zero_half (r := r) hr π hπ
  have hone :
      mass 0 + mass 2 * (1 / 2 : ENNReal) = mass 1 :=
    figure17_2_invariantBalance_one_half (r := r) hr π hπ
  have hzero_real :
      (mass 1).toReal * (1 / 2 : ℝ) = (mass 0).toReal := by
    simpa [ENNReal.toReal_mul, hmass_ne_top 1] using congrArg ENNReal.toReal hzero
  have hone_real :
      (mass 0).toReal + (mass 2).toReal * (1 / 2 : ℝ) = (mass 1).toReal := by
    have hmul2 : mass 2 * (1 / 2 : ENNReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (hmass_ne_top 2) (by simp)
    have hone_toReal := congrArg ENNReal.toReal hone
    rw [ENNReal.toReal_add (hmass_ne_top 0) hmul2, ENNReal.toReal_mul] at hone_toReal
    simpa [hmass_ne_top 0, hmass_ne_top 2] using
      hone_toReal
  have htwo_real : (mass 2).toReal = (mass 1).toReal := by
    linarith
  have hconst_pair :
      ∀ m : ℕ, (mass (m + 1)).toReal = (mass 1).toReal ∧
        (mass (m + 2)).toReal = (mass 1).toReal := by
    intro m
    induction m with
    | zero =>
        exact ⟨rfl, htwo_real⟩
    | succ m ih =>
        rcases ih with ⟨hm1, hm2⟩
        have hsucc :
            mass (m + 1) * (1 / 2 : ENNReal) + mass (m + 3) * (1 / 2 : ENNReal) =
              mass (m + 2) :=
          figure17_2_invariantBalance_succ_half (r := r) hr π hπ m
        have hsucc_real :
            (mass (m + 1)).toReal * (1 / 2 : ℝ) +
                (mass (m + 3)).toReal * (1 / 2 : ℝ) =
              (mass (m + 2)).toReal := by
          have hmul13 : mass (m + 1) * (1 / 2 : ENNReal) ≠ ⊤ :=
            ENNReal.mul_ne_top (hmass_ne_top (m + 1)) (by simp)
          have hmul33 : mass (m + 3) * (1 / 2 : ENNReal) ≠ ⊤ :=
            ENNReal.mul_ne_top (hmass_ne_top (m + 3)) (by simp)
          have hsucc_toReal := congrArg ENNReal.toReal hsucc
          rw [ENNReal.toReal_add hmul13 hmul33, ENNReal.toReal_mul, ENNReal.toReal_mul] at hsucc_toReal
          simpa [hmass_ne_top (m + 1), hmass_ne_top (m + 3), hmass_ne_top (m + 2)] using
            hsucc_toReal
        have hm3 : (mass (m + 3)).toReal = (mass 1).toReal := by
          linarith
        exact ⟨hm2, hm3⟩
  have hconst :
      ∀ k : ℕ, 0 < k → mass k = mass 1 := by
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, rfl⟩
    have hm : (mass (m + 1)).toReal = (mass 1).toReal := (hconst_pair m).1
    exact (ENNReal.toReal_eq_toReal_iff' (hmass_ne_top (m + 1)) (hmass_ne_top 1)).mp hm
  have hmass_one_zero : mass 1 = 0 := by
    by_contra hmass_one_zero
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hmass_one_zero (by simp : (1 : ENNReal) ≠ ⊤)
    have hsum :
        ∑ x ∈ Finset.Icc 1 N, mass x = N * mass 1 := by
      calc
        ∑ x ∈ Finset.Icc 1 N, mass x = ∑ x ∈ Finset.Icc 1 N, mass 1 := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          exact hconst x (Finset.mem_Icc.mp hx).1
        _ = N * mass 1 := by
          simp [Nat.card_Icc]
    have hle :
        ∑ x ∈ Finset.Icc 1 N, mass x ≤ 1 := by
      calc
        ∑ x ∈ Finset.Icc 1 N, mass x = (π : Measure ℕ) (Finset.Icc 1 N : Set ℕ) := by
          simpa [mass] using
            (sum_measure_singleton (μ := (π : Measure ℕ)) (s := Finset.Icc 1 N)).symm
        _ ≤ (π : Measure ℕ) Set.univ := by
              exact measure_mono (by intro x hx; simp)
        _ = 1 := by simp
    have hNle : N * mass 1 ≤ 1 := by
      simpa [hsum] using hle
    exact (not_lt_of_ge hNle) hN
  rcases n with _ | n
  · have hmass_zero_real : (mass 0).toReal = 0 := by
      simpa [hmass_one_zero] using hzero_real.symm
    rcases (ENNReal.toReal_eq_zero_iff (mass 0)).1 hmass_zero_real with hzero0 | htop0
    · exact hzero0
    · exact False.elim (hmass_ne_top 0 htop0)
  · simpa [mass, hmass_one_zero] using hconst (n + 1) (Nat.succ_pos _)

/-- At the critical parameter `r = 1 / 2`, no state of the reflected walk can be
positive recurrent. -/
private theorem figure17_2_not_positiveRecurrentState_of_eq_half
    (hr : (r : ENNReal) = 1 / 2) (x : ℕ) :
    ¬ IsPositiveRecurrentState P X x := by
  intro hx
  obtain ⟨π, hπinv, hπx⟩ :=
    ProbabilityTheory.existsInvariantDistribution_of_posRecurrent
      (κ := fun n : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ n)
      (P := P) (X := X) x hx
  have hπinv_one :
      Kernel.Invariant (discreteMatrixKernel (transitionMatrix r))
        (π : Measure ℕ) := by
    simpa [pow_one] using hπinv
  have hzero :
      (π : Measure ℕ) ({x} : Set ℕ) = 0 :=
    figure17_2_invariantDistribution_singleton_eq_zero_of_eq_half
      (r := r) hr π hπinv_one x
  exact hπx.ne' hzero

/-- When `0 < r < 1`, the the reflected walk chain communicates between any two
states by following a monotone path. -/
private theorem figure17_2_isIrreducible
    (hr0 : 0 < (r : ENNReal)) (hr1 : (r : ENNReal) < 1) :
    ProbabilityTheory.IsIrreducibleMarkovChain P X := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    have hforward :
        0 <
          ((discreteMatrixKernel (transitionMatrix r) ^ 1) x) ({x + 1} : Set ℕ) := by
      -- Proof comment: every state has a one-step right move with positive mass when `r > 0`.
      simpa using figure17_2_rightPathStepMass_pos (r := r) hr0 x 1
    have hback :
        0 <
          (discreteMatrixKernel (transitionMatrix r) (x + 1)) ({x} : Set ℕ) := by
      -- Proof comment: from `x + 1` there is a one-step left move back to `x` whenever `r < 1`.
      simpa [pow_one, Nat.add_comm] using figure17_2_leftPathStepMass_pos (r := r) hr1 x 1
    have hstep :
        0 <
          ((discreteMatrixKernel (transitionMatrix r) ^ 2) x) ({x} : Set ℕ) := by
      -- Proof comment: concatenating the positive right move with the positive left move yields a
      -- concrete two-step return path to `x`.
      simpa [pow_one] using
        figure17_2_discreteKernel_singleton_pos_succ
          (r := r) (n := 1) (x := x) (y := x + 1) (z := x) hforward hback
    exact
      figure17_2_everHitsProbability_pos_of_posStepMass
        (r := r) (P := P) (X := X) (by simp) hstep
  · by_cases hxy_lt : x < y
    · -- Proof comment: if `x < y`, a finite right-moving path reaches `y` with positive mass.
      exact figure17_2_everHitsProbability_fromBelow_pos
        (r := r) (P := P) (X := X) hr0 hxy_lt
    · have hyx_lt : y < x := lt_of_le_of_ne (Nat.le_of_not_gt hxy_lt) (Ne.symm hxy)
      have hstep :
          0 <
            ((discreteMatrixKernel (transitionMatrix r) ^ (x - y)) x) ({y} : Set ℕ) := by
        -- Proof comment: if `y < x`, follow the monotone left-moving path from `x` down to `y`.
        simpa [Nat.add_sub_of_le hyx_lt.le] using
          figure17_2_leftPathStepMass_pos (r := r) hr1 y (x - y)
      exact
        figure17_2_everHitsProbability_pos_of_posStepMass
          (r := r) (P := P) (X := X) (Nat.sub_pos_of_lt hyx_lt) hstep

/-- In a realization of the reflected walk with `0 < r < 1`, recurrence of zero implies
recurrence of every state by irreducibility. -/
private theorem figure17_2_allStatesRecurrent_of_zero_recurrent
    (hr0 : 0 < (r : ENNReal)) (hr1 : (r : ENNReal) < 1)
    (hzero : IsRecurrentState P X 0) :
    ∀ x : ℕ, IsRecurrentState P X x := by
  have hirr : ProbabilityTheory.IsIrreducibleMarkovChain P X :=
    figure17_2_isIrreducible (r := r) (P := P) (X := X) hr0 hr1
  intro x
  exact
    _root_.ProbabilityTheory.IsRecurrentState.of_hit_pos
      (κ := fun n : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ n)
      (P := P) (X := X) hzero (hirr 0 x)

/-- When `0 < r < 1`, transience of zero implies transience of every state by irreducibility. -/
private theorem figure17_2_allStatesTransient_of_zero_transient
    (hr0 : 0 < (r : ENNReal)) (hr1 : (r : ENNReal) < 1)
    (hzero : IsTransientState P X 0) :
    ∀ x : ℕ, IsTransientState P X x := by
  have hirr : ProbabilityTheory.IsIrreducibleMarkovChain P X :=
    figure17_2_isIrreducible (r := r) (P := P) (X := X) hr0 hr1
  rcases ProbabilityTheory.irreducibleMarkovChain_recurrent_or_transient
      (p := transitionMatrix r) (P := P) (X := X) hirr with hrec | htrans
  · have hnot_zero_transient : ¬ ProbabilityTheory.IsTransientState P X 0 := by
      rw [ProbabilityTheory.IsTransientState, hrec 0]
      simp
    exact False.elim (hnot_zero_transient hzero)
  · exact htrans

/-- At `r = 1`, the the reflected walk chain moves deterministically one step to
the right. -/
private theorem figure17_2_oneStepLaw_eq_dirac_of_eq_one
    (hr : (r : ENNReal) = 1) (x : ℕ) :
    discreteMatrixKernel (transitionMatrix r) x = Measure.dirac (x + 1) := by
  -- Proof comment: the row of the transition matrix has a single nonzero entry at `x + 1`.
  rw [Measure.ext_iff_singleton]
  intro y
  rw [discreteMatrixKernel_apply_singleton]
  cases x with
  | zero =>
      by_cases hy : y = 1
      · subst hy
        simp [transitionMatrix, hr]
      · simp [transitionMatrix, hr, hy]
  | succ n =>
      by_cases hy : y = n + 2
      · subst hy
        simp [transitionMatrix, hr]
      · simp [transitionMatrix, hr, hy]

/-- At `r = 1`, every deterministic-time law is a Dirac mass on the
state reached by repeatedly moving one step to the right. -/
private theorem figure17_2_powLaw_eq_dirac_of_eq_one
    (hr : (r : ENNReal) = 1) (x n : ℕ) :
    (discreteMatrixKernel (transitionMatrix r) ^ n) x = Measure.dirac (x + n) := by
  induction n generalizing x with
  | zero =>
      -- Proof comment: the zero-step law is the identity kernel, hence the Dirac mass at `x`.
      rw [pow_zero]
      rw [Measure.ext_iff_singleton]
      intro y
      simpa using!
        congrArg (fun μ : Measure ℕ ↦ μ ({y} : Set ℕ)) (Kernel.id_apply x)
  | succ n ih =>
      -- Proof comment: one more kernel step from the inductive Dirac state uses the already
      -- identified deterministic one-step law.
      rw [Measure.ext_iff_singleton]
      intro y
      rw [Kernel.pow_succ_apply_eq_lintegral _ n x (measurableSet_singleton y)]
      rw [ih]
      simpa [discreteMatrixKernel_apply, Measure.sum_apply _ (measurableSet_singleton y),
        Nat.add_assoc] using
        congrArg (fun μ : Measure ℕ ↦ μ ({y} : Set ℕ))
          (figure17_2_oneStepLaw_eq_dirac_of_eq_one (r := r) hr (x + n))

/-- At `r = 1`, every state is transient because the chain never returns
after moving strictly to the right. -/
private theorem figure17_2_allStatesTransient_of_eq_one
    (hr : (r : ENNReal) = 1) :
    ∀ x : ℕ, IsTransientState P X x := by
  intro x
  rw [IsTransientState, everHitsProbability_def]
  have hUnion :
      {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = ⋃ n : ℕ, {ω | X n.succ ω = x} := by
    ext ω
    constructor
    · rintro ⟨n, hn, hnx⟩
      rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
      exact Set.mem_iUnion.2 ⟨m, by simpa using hnx⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
      exact ⟨n.succ, Nat.succ_pos _, by simpa using hn⟩
  have hslice_zero : ∀ n : ℕ, (P x : Measure Ω) {ω | X n.succ ω = x} = 0 := by
    intro n
    let hReal :
        IsMarkovProcessRealization
          (fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) P X := inferInstance
    have hpreimage : {ω | X n.succ ω = x} = X n.succ ⁻¹' ({x} : Set ℕ) := by
      ext ω
      simp
    rw [hpreimage]
    rw [← Measure.map_apply (hReal.measurable_process n.succ) (measurableSet_singleton x)]
    rw [hReal.transition_eq x n.succ]
    rw [figure17_2_powLaw_eq_dirac_of_eq_one (r := r) hr x n.succ]
    simp
  have hhit_zero :
      (P x : Measure Ω) {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} = 0 := by
    rw [hUnion]
    refine measure_iUnion_null ?_
    intro n
    exact hslice_zero n
  -- Proof comment: every positive-time return slice has zero mass, so the ever-return event has
  -- probability `0`, which is certainly `< 1`.
  simp [Measure.real_def, hhit_zero]

/-- In the right-drift regime, the finite no-hit probabilities dominate
the harmonic profile `1 - q^k` with `q = (1 - r) / r`. -/
private theorem figure17_2_noHitHorizon_real_lowerBound_of_half_lt
    (hrhalf : 1 / 2 < (r : ENNReal)) (hr1 : (r : ENNReal) < 1) :
    ∀ k M : ℕ,
      1 - (((1 - ((r : ENNReal).toReal)) / ((r : ENNReal).toReal)) : ℝ) ^ k ≤
        (P k : Measure Ω).real (noHitHorizon X 0 0 M) := by
  let ρ : ℝ := (r : ENNReal).toReal
  let q : ℝ := (1 - ρ) / ρ
  have hr_top : (r : ENNReal) ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt r.2.2 (by simp))
  have hρ_gt_half : (1 / 2 : ℝ) < ρ := by
    simpa [ρ] using (ENNReal.toReal_lt_toReal (by simp) hr_top).2 hrhalf
  have hρ_pos : 0 < ρ := by
    linarith
  have hρ_lt_one : ρ < 1 := by
    simpa [ρ] using (ENNReal.toReal_lt_toReal hr_top ENNReal.one_ne_top).2 hr1
  have hρ_nonneg : 0 ≤ ρ := le_of_lt hρ_pos
  have hone_sub_nonneg : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_lt_one.le
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg hone_sub_nonneg hρ_nonneg
  have hq_lt_one : q < 1 := by
    have hnum_lt : 1 - ρ < ρ := by
      linarith
    dsimp [q]
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    field_simp [hρ_ne]
    linarith
  have hqmul : q * ρ = 1 - ρ := by
    dsimp [q]
    field_simp [hρ_pos.ne]
  have hstep_one :
      ρ * (1 - q ^ 2) = 1 - q := by
    have hqq : ρ * q ^ 2 = q * (1 - ρ) := by
      calc
        ρ * q ^ 2 = (q * ρ) * q := by ring
        _ = (1 - ρ) * q := by rw [hqmul]
        _ = q * (1 - ρ) := by ring
    calc
      ρ * (1 - q ^ 2) = ρ - ρ * q ^ 2 := by ring
      _ = ρ - q * (1 - ρ) := by rw [hqq]
      _ = ρ - q + q * ρ := by ring
      _ = 1 - q := by linarith [hqmul]
  have hstep_succ :
      ∀ n : ℕ,
        (1 - q ^ (n + 1)) * (1 - ρ) + (1 - q ^ (n + 3)) * ρ = 1 - q ^ (n + 2) := by
    intro n
    have hcoeff :
        (1 - ρ) + ρ * q ^ 2 = q := by
      calc
        (1 - ρ) + ρ * q ^ 2 = q * ρ + ρ * q ^ 2 := by rw [hqmul]
        _ = q * (ρ + ρ * q) := by ring
        _ = q * 1 := by
              have hone : ρ + ρ * q = 1 := by
                linarith [hqmul]
              rw [hone]
        _ = q := by ring
    have hpow :
        q ^ (n + 3) = q ^ (n + 1) * q ^ 2 := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add]
    calc
      (1 - q ^ (n + 1)) * (1 - ρ) + (1 - q ^ (n + 3)) * ρ
          = (1 - ρ) + ρ - ((1 - ρ) * q ^ (n + 1) + ρ * q ^ (n + 3)) := by ring
      _ = 1 - ((1 - ρ) * q ^ (n + 1) + ρ * q ^ (n + 3)) := by linarith
      _ = 1 - (q ^ (n + 1) * ((1 - ρ) + ρ * q ^ 2)) := by
            rw [hpow]
            ring
      _ = 1 - (q ^ (n + 1) * q) := by rw [hcoeff]
      _ = 1 - q ^ (n + 2) := by
            rw [show n + 2 = (n + 1) + 1 by omega, pow_add]
            ring
  intro k M
  change 1 - q ^ k ≤ (P k : Measure Ω).real (noHitHorizon X 0 0 M)
  induction M generalizing k with
  | zero =>
      have hbase : (P k : Measure Ω).real (noHitHorizon X 0 0 0) = 1 := by
        have hset : noHitHorizon X 0 0 0 = Set.univ := by
          ext ω
          constructor
          · intro _
            simp
          · intro _
            intro m hm1 hm0 hmEq
            omega
        simp [Measure.real_def, hset]
      rw [hbase]
      exact sub_le_self _ (pow_nonneg hq_nonneg k)
  | succ M ih =>
      cases k with
      | zero =>
          -- Proof comment: the state `0` case only needs the trivial nonnegativity lower bound
          -- because `1 - q^0 = 0`.
          simpa [q] using
            (measureReal_nonneg (μ := (P 0 : Measure Ω))
              (s := noHitHorizon X 0 0 (M + 1)))
      | succ k =>
          cases k with
          | zero =>
              have hstep :
                  (P 1 : Measure Ω).real (noHitHorizon X 0 0 (M + 1)) =
                    (P 2 : Measure Ω).real (noHitHorizon X 0 0 M) * ρ := by
                simpa [ρ, Measure.real_def, ENNReal.toReal_mul, hr_top, measure_ne_top _ _] using
                  congrArg ENNReal.toReal
                    (figure17_2_noHitHorizon_step_one (r := r) (P := P) (X := X) M)
              have hmul :
                  ρ * (1 - q ^ 2) ≤
                    (P 2 : Measure Ω).real (noHitHorizon X 0 0 M) * ρ := by
                simpa [mul_comm] using mul_le_mul_of_nonneg_right (ih 2) hρ_nonneg
              calc
                1 - q ^ (0 + 1) = ρ * (1 - q ^ 2) := by simpa using hstep_one.symm
                _ ≤ (P 2 : Measure Ω).real (noHitHorizon X 0 0 M) * ρ := hmul
                _ = (P 1 : Measure Ω).real (noHitHorizon X 0 0 (M + 1)) := hstep.symm
          | succ n =>
              have hleft_ne_top :
                  (P (n + 1) : Measure Ω) (noHitHorizon X 0 0 M) * (1 - (r : ENNReal)) ≠ ⊤ :=
                ENNReal.mul_ne_top (measure_ne_top _ _) (by simp [hr_top])
              have hright_ne_top :
                  (P (n + 3) : Measure Ω) (noHitHorizon X 0 0 M) * (r : ENNReal) ≠ ⊤ :=
                ENNReal.mul_ne_top (measure_ne_top _ _) hr_top
              have hstep :
                  (P (n + 2) : Measure Ω).real (noHitHorizon X 0 0 (M + 1)) =
                    (P (n + 1) : Measure Ω).real (noHitHorizon X 0 0 M) * (1 - ρ) +
                      (P (n + 3) : Measure Ω).real (noHitHorizon X 0 0 M) * ρ := by
                have hstep' := congrArg ENNReal.toReal
                  (figure17_2_noHitHorizon_step_succ (r := r) (P := P) (X := X) n M)
                rw [ENNReal.toReal_add hleft_ne_top hright_ne_top, ENNReal.toReal_mul,
                  ENNReal.toReal_mul] at hstep'
                rw [ENNReal.toReal_sub_of_le r.2.2 (by simp)] at hstep'
                simpa [ρ, Measure.real_def, measure_ne_top _ _] using hstep'
              have hmul1 :
                  (1 - q ^ (n + 1)) * (1 - ρ) ≤
                    (P (n + 1) : Measure Ω).real (noHitHorizon X 0 0 M) * (1 - ρ) := by
                exact mul_le_mul_of_nonneg_right (ih (n + 1)) hone_sub_nonneg
              have hmul2 :
                  (1 - q ^ (n + 3)) * ρ ≤
                    (P (n + 3) : Measure Ω).real (noHitHorizon X 0 0 M) * ρ := by
                exact mul_le_mul_of_nonneg_right (ih (n + 3)) hρ_nonneg
              calc
                1 - q ^ (n + 2) =
                    (1 - q ^ (n + 1)) * (1 - ρ) + (1 - q ^ (n + 3)) * ρ := by
                      symm
                      exact hstep_succ n
                _ ≤ (P (n + 1) : Measure Ω).real (noHitHorizon X 0 0 M) * (1 - ρ) +
                      (P (n + 3) : Measure Ω).real (noHitHorizon X 0 0 M) * ρ :=
                      add_le_add hmul1 hmul2
                _ = (P (n + 2) : Measure Ω).real (noHitHorizon X 0 0 (M + 1)) :=
                    hstep.symm

/-- When `1 / 2 < r < 1`, the finite-horizon lower bound gives a positive probability of
never returning to zero. -/
private theorem figure17_2_zero_transient_of_half_lt
    (hrhalf : 1 / 2 < (r : ENNReal)) (hr1 : (r : ENNReal) < 1) :
    IsTransientState P X 0 := by
  let ρ : ℝ := (r : ENNReal).toReal
  let q : ℝ := (1 - ρ) / ρ
  let μ1 : Measure Ω := P 1
  let hitWithin : ℕ → Set Ω := fun M ↦ {ω | ∃ n ∈ Set.Icc 1 M, X n ω = 0}
  have hr_top : (r : ENNReal) ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt r.2.2 (by simp))
  have hρ_lt_one : ρ < 1 := by
    simpa [ρ] using (ENNReal.toReal_lt_toReal hr_top ENNReal.one_ne_top).2 hr1
  have hρ_gt_half : (1 / 2 : ℝ) < ρ := by
    simpa [ρ] using (ENNReal.toReal_lt_toReal (by simp) hr_top).2 hrhalf
  have hρ_pos : 0 < ρ := by
    linarith
  have hq_lt_one : q < 1 := by
    have hnum_lt : 1 - ρ < ρ := by
      linarith
    dsimp [q]
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    field_simp [hρ_ne]
    linarith
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (sub_nonneg.mpr hρ_lt_one.le) hρ_pos.le
  have hnohit_lower :
      ∀ k M : ℕ, 1 - q ^ k ≤ (P k : Measure Ω).real (noHitHorizon X 0 0 M) :=
    figure17_2_noHitHorizon_real_lowerBound_of_half_lt
      (r := r) (P := P) (X := X) hrhalf hr1
  have hhitWithin_bound : ∀ M : ℕ, μ1.real (hitWithin M) ≤ q := by
    intro M
    have hprob :
        μ1.real (hitWithin M) = 1 - μ1.real (noHitHorizon X 0 0 M) := by
      have hEq : hitWithin M = (noHitHorizon X 0 0 M)ᶜ := by
        ext ω
        constructor
        · intro hω hnohit
          rcases hω with ⟨n, hn, hnx⟩
          exact (hnohit n hn.1 hn.2 (by simpa [zero_add] using hnx)).elim
        · intro hω
          by_contra hhit
          exact hω <| by
            intro n hn1 hnM hnEq
            exact hhit ⟨n, ⟨hn1, hnM⟩, by simpa [zero_add] using hnEq⟩
      rw [hEq, probReal_compl_eq_one_sub (μ := μ1)]
      exact
        measurableSet_noHitHorizon (κ := fun k : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ k) (P := P) (X := X)
          0 0 M
    have hlower : 1 - q ≤ μ1.real (noHitHorizon X 0 0 M) := by
      simpa [q] using! hnohit_lower 1 M
    rw [hprob]
    nlinarith
  have hUnion : {ω | ∃ n : ℕ, 0 < n ∧ X n ω = 0} = ⋃ M : ℕ, hitWithin M := by
    ext ω
    constructor
    · rintro ⟨n, hn, hnx⟩
      exact Set.mem_iUnion.2 ⟨n, ⟨n, ⟨by simpa using! hn, le_rfl⟩, hnx⟩⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨M, hM⟩
      rcases hM with ⟨n, hn, hnx⟩
      exact ⟨n, hn.1, hnx⟩
  have hmono : Directed (· ⊆ ·) hitWithin := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro ω hω
      rcases hω with ⟨n, hn, hnx⟩
      exact ⟨n, ⟨hn.1, le_trans hn.2 (le_max_left _ _)⟩, hnx⟩
    · intro ω hω
      rcases hω with ⟨n, hn, hnx⟩
      exact ⟨n, ⟨hn.1, le_trans hn.2 (le_max_right _ _)⟩, hnx⟩
  have hμ1 :
      μ1 (⋃ M : ℕ, hitWithin M) = ⨆ M : ℕ, μ1 (hitWithin M) := hmono.measure_iUnion
  have hiSup_ne_top : (⨆ M : ℕ, μ1 (hitWithin M)) ≠ ⊤ := by
    apply ne_of_lt
    calc
      ⨆ M : ℕ, μ1 (hitWithin M) = μ1 (⋃ M : ℕ, hitWithin M) := hμ1.symm
      _ ≤ μ1 Set.univ := measure_mono (by intro ω hω; simp)
      _ = 1 := by simp [μ1]
      _ < ⊤ := by simp
  have hsup_le :
      ⨆ M : ℕ, μ1 (hitWithin M) ≤ ENNReal.ofReal q := by
    refine iSup_le fun M ↦ ?_
    have hboundReal :
        (μ1 (hitWithin M)).toReal ≤ (ENNReal.ofReal q).toReal := by
      simpa [Measure.real_def, ENNReal.toReal_ofReal hq_nonneg] using hhitWithin_bound M
    exact
      (ENNReal.toReal_le_toReal (measure_ne_top μ1 _) ENNReal.ofReal_ne_top).1 hboundReal
  have hhit_one_zero_le_q : everHitsProbability P X 1 0 ≤ q := by
    rw [everHitsProbability_def, hUnion, Measure.real_def, hμ1]
    simpa [ENNReal.toReal_ofReal hq_nonneg] using
      (ENNReal.toReal_le_toReal hiSup_ne_top ENNReal.ofReal_ne_top).2 hsup_le
  have hhit_one_zero_lt_one : everHitsProbability P X 1 0 < 1 := lt_of_le_of_lt hhit_one_zero_le_q hq_lt_one
  have hreturn_lt_one : everHitsProbability P X 0 0 < 1 := by
    rw [figure17_2_returnProbability_zero_eq_hitProbability_one_zero (r := r) (P := P) (X := X)]
    exact hhit_one_zero_lt_one
  -- Proof comment: the right-drift lower bound leaves uniformly positive mass on the no-hit tail,
  -- so the return probability of `0` is strictly smaller than `1`.
  simpa [IsTransientState] using hreturn_lt_one

/-- At the critical right-step probability `r = 1 / 2`, the positive-time return probability
from zero to zero is one. -/
private theorem figure17_2_returnProbability_zero_zero_eq_one_half
    (hr : (r : ENNReal) = 1 / 2) :
    everHitsProbability P X 0 0 = 1 := by
  -- At `r = 1 / 2` the first-step equations are harmonic, and boundedness forces
  -- their common difference to vanish.
  let a : ℕ → ℝ := fun k ↦ everHitsProbability P X k 0
  have hrReal : (r : ENNReal).toReal = (1 / 2 : ℝ) := by
    rw [hr]
    norm_num [ENNReal.toReal_ofReal]
  have hOneSubReal : (1 - (r : ENNReal)).toReal = (1 / 2 : ℝ) := by
    rw [hr]
    norm_num [ENNReal.toReal_ofReal]
  have hnonneg : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    dsimp [a]
    rw [everHitsProbability_def]
    exact measureReal_nonneg
  have hone : ∀ k : ℕ, a k ≤ 1 := by
    intro k
    dsimp [a]
    rw [everHitsProbability_def]
    exact measureReal_le_one
  have hstepOne :
      a 1 = 1 / 2 + (1 / 2 : ℝ) * a 2 := by
    have hraw := figure17_2_hitProbability_zero_step_one (r := r) (P := P) (X := X)
    simpa [a, hrReal, hOneSubReal] using hraw
  have hstepSucc :
      ∀ n : ℕ, 2 * a (n + 2) = a (n + 1) + a (n + 3) := by
    intro n
    have hraw := figure17_2_hitProbability_zero_step_succ (r := r) (P := P) (X := X) n
    have hraw' :
        a (n + 2) = (1 - (r : ENNReal)).toReal * a (n + 1) + (r : ENNReal).toReal * a (n + 3) := by
      simpa [a] using hraw
    have hrawHalf :
        a (n + 2) = (1 / 2 : ℝ) * a (n + 1) + (1 / 2 : ℝ) * a (n + 3) := by
      simpa [hrReal, hOneSubReal] using hraw'
    nlinarith [hrawHalf]
  let d : ℝ := a 2 - a 1
  have hdiff : ∀ n : ℕ, a (n + 2) - a (n + 1) = d := by
    intro n
    induction n with
    | zero =>
        simp [d]
    | succ n ih =>
        have hstep := hstepSucc n
        have : a (n + 3) - a (n + 2) = a (n + 2) - a (n + 1) := by
          nlinarith
        exact this.trans ih
  have hlinear : ∀ n : ℕ, a (n + 1) = a 1 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero =>
        simp [d]
    | succ n ih =>
        have hdiffn : a (n + 2) - a (n + 1) = d := hdiff n
        calc
          a (n + 2) = a (n + 1) + d := by
            nlinarith
          _ = (a 1 + (n : ℝ) * d) + d := by rw [ih]
          _ = a 1 + ((n + 1 : ℕ) : ℝ) * d := by
            have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by
              norm_num
            rw [hcast]
            ring
  have hd_eq_zero : d = 0 := by
    by_contra hd_ne
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · have hpos : 0 < -d := by
        linarith
      obtain ⟨N, hN⟩ : ∃ N : ℕ, a 1 / (-d) < N := exists_nat_gt (a 1 / (-d))
      have hmul : a 1 < (N : ℝ) * (-d) := by
        exact (div_lt_iff₀ hpos).mp <| by simpa [mul_comm] using hN
      have hlt : a 1 + (N : ℝ) * d < 0 := by
        nlinarith
      have hlt' : a (N + 1) < 0 := by
        rw [hlinear N]
        exact hlt
      exact (not_lt_of_ge (hnonneg (N + 1))) hlt'
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 - a 1) / d < N := exists_nat_gt ((1 - a 1) / d)
      have hmul : 1 - a 1 < (N : ℝ) * d := by
        exact (div_lt_iff₀ hd_pos).mp <| by simpa [mul_comm] using hN
      have hgt : 1 < a 1 + (N : ℝ) * d := by
        nlinarith
      have hgt' : 1 < a (N + 1) := by
        rw [hlinear N]
        exact hgt
      exact (not_lt_of_ge (hone (N + 1))) hgt'
  have ha2_eq : a 2 = a 1 := by
    have : a 2 - a 1 = 0 := by
      simpa [d] using hd_eq_zero
    nlinarith
  have ha1_eq_one : a 1 = 1 := by
    rw [ha2_eq] at hstepOne
    nlinarith
  -- Proof comment: the return probability at `0` equals the hit probability of `0` from `1`, so
  -- the critical anchor closes once the harmonic recurrence forces `a 1 = 1`.
  simpa [a] using
    (figure17_2_returnProbability_zero_eq_hitProbability_one_zero (r := r) (P := P) (X := X)).trans
      ha1_eq_one

/-- State zero is recurrent at the critical right-step probability `r = 1 / 2`. -/
private theorem figure17_2_zero_recurrent_of_eq_half
    (hr : (r : ENNReal) = 1 / 2) :
    IsRecurrentState P X 0 := by
  -- Proof comment: the critical recurrence anchor is exactly the identity `everHitsProbability P X 0 0 = 1`.
  simpa [IsRecurrentState] using
    figure17_2_returnProbability_zero_zero_eq_one_half (r := r) (P := P) (X := X) hr

/-- Every state of a realized reflected walk is transient when `1 / 2 < r ≤ 1`. -/
theorem transient_of_half_lt
    (hrhalf : 1 / 2 < (r : ENNReal)) :
    ∀ x : ℕ, IsTransientState P X x := by
  by_cases hr_eq_one : (r : ENNReal) = 1
  · -- Proof comment: at `r = 1`, the chain is the deterministic right shift, so every state is
    -- transient without any irreducibility argument.
    exact figure17_2_allStatesTransient_of_eq_one (r := r) (P := P) (X := X) hr_eq_one
  · have hr0 : 0 < (r : ENNReal) := lt_trans (by norm_num) hrhalf
    have hr1 : (r : ENNReal) < 1 := lt_of_le_of_ne r.2.2 hr_eq_one
    have hzero : IsTransientState P X 0 :=
      figure17_2_zero_transient_of_half_lt (r := r) (P := P) (X := X) hrhalf hr1
    -- Irreducibility propagates transience from zero to every state.
    exact
      figure17_2_allStatesTransient_of_zero_transient
        (r := r) (P := P) (X := X) hr0 hr1 hzero

/-- Every state of a realized reflected walk is positive recurrent when `0 < r < 1 / 2`. -/
theorem positiveRecurrent_of_lt_half
    (hr0 : 0 < (r : ENNReal)) (hrhalf : (r : ENNReal) < 1 / 2) :
    IsPositiveRecurrentMarkovChain P X := by
  obtain ⟨π, hπinv, hπ0⟩ :=
    figure17_2_existsInvariantDistribution_zeroMass_pos_of_lt_half (r := r) hr0 hrhalf
  have hπinvPow :
      Kernel.Invariant
        ((fun n : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ n) 1)
        (π : Measure ℕ) := by
    simpa [pow_one] using hπinv
  have hpos0 : ProbabilityTheory.IsPositiveRecurrentState P X 0 :=
    ProbabilityTheory.posRecurrent_of_invariantMass_pos
      (κ := fun n : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ n)
      (P := P) (X := X) (y := 0) hπinvPow hπ0
  intro x
  by_cases hx0 : x = 0
  · simpa [hx0] using hpos0
  · have hx_pos : 0 < x := Nat.pos_iff_ne_zero.mpr hx0
    have hstep :
        0 < ((discreteMatrixKernel (transitionMatrix r) ^ x) 0) ({x} : Set ℕ) := by
      simpa [Nat.zero_add] using figure17_2_rightPathStepMass_pos (r := r) hr0 0 x
    have hhit : 0 < everHitsProbability P X 0 x :=
      figure17_2_everHitsProbability_pos_of_posStepMass (r := r) (P := P) (X := X) hx_pos hstep
    exact
      ProbabilityTheory.posRecurrent_of_everHits_pos
        (κ := fun n : ℕ ↦ discreteMatrixKernel (transitionMatrix r) ^ n)
        (P := P) (X := X) (x := 0) (y := x) hpos0 hhit

/-- Every state of a realized reflected walk is null recurrent when `r = 1 / 2`. -/
theorem nullRecurrent_of_eq_half
    (hr : (r : ENNReal) = 1 / 2) :
    IsNullRecurrentMarkovChain P X := by
  have hr0 : 0 < (r : ENNReal) := by
    rw [hr]
    norm_num
  have hr1 : (r : ENNReal) < 1 := by
    rw [hr]
    norm_num
  have hzero : IsRecurrentState P X 0 :=
    figure17_2_zero_recurrent_of_eq_half (r := r) (P := P) (X := X) hr
  intro x
  refine
    ⟨figure17_2_allStatesRecurrent_of_zero_recurrent
        (r := r) (P := P) (X := X) hr0 hr1 hzero x,
      figure17_2_not_positiveRecurrentState_of_eq_half (r := r) (P := P) (X := X) hr x⟩

end Realization

end ProbabilityTheory.ReflectedNatWalk
