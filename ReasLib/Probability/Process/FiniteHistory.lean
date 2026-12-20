/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Filtration

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Probability.Process.Predictable
public import ReasLib.MeasureTheory.MeasurableSpace.FactorsThrough

/-!
# Finite process histories and predictability

The σ-algebra of the first `n` coin tosses is the pullback along their history
tuple. A natural-valued process is strongly predictable for this filtration
exactly when its initial value is constant across samples and its value at
`n + 1` depends only on the first `n` tosses.

For general processes, finite-history events are fibers of tuples of evaluations.
The module relates their measurability to the generated filtration and gives
identities for appending or slicing a history at a present value.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

open MeasureTheory
open scoped MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The first `n` outcomes of a coin-toss process, viewed as a history indexed by `Fin n`. -/
@[expose] def coinTossHistory (D : ℕ → Ω → Bool) (n : ℕ) : Ω → Fin n → Bool :=
  fun ω i ↦ D i.val ω

variable {D : ℕ → Ω → Bool}

private lemma coinTossHistory_prefix_factorsThrough {m n : ℕ} (hmn : m ≤ n) :
    (coinTossHistory D m).FactorsThrough (coinTossHistory D n) := by
  intro ω ω' hω
  funext i
  exact congr_fun hω ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩

variable [mΩ : MeasurableSpace Ω]

/-- The length-`n` coin-toss history is measurable whenever each single toss is measurable. -/
theorem measurable_coinTossHistory (hD : ∀ n, Measurable (D n)) (n : ℕ) :
    Measurable (coinTossHistory D n) :=
  Measurable.of_eval fun i ↦ hD i.val

/-- The natural filtration of the finite-history process
`ω ↦ (D₀(ω), ..., D_{n-1}(ω))` for a sequence of measurable coin tosses. -/
@[expose] def coinTossFiltration (hD : ∀ n, Measurable (D n)) : Filtration ℕ mΩ :=
  Filtration.natural (coinTossHistory D) fun n ↦ (measurable_coinTossHistory hD n).stronglyMeasurable

/-- The time-`n` σ-algebra of the coin-toss filtration is the pullback along the
length-`n` history map. -/
theorem coinTossFiltration_apply (hD : ∀ n, Measurable (D n)) (n : ℕ) :
    coinTossFiltration hD n = MeasurableSpace.comap (coinTossHistory D n) inferInstance := by
  change (⨆ m ≤ n, MeasurableSpace.comap (coinTossHistory D m) inferInstance) =
    MeasurableSpace.comap (coinTossHistory D n) inferInstance
  apply le_antisymm
  · refine iSup₂_le fun m hmn ↦ ?_
    exact (Measurable.iff_factorsThrough_of_finite.mpr
      (coinTossHistory_prefix_factorsThrough (D := D) hmn)).comap_le
  · exact le_iSup_of_le n <| le_iSup_of_le le_rfl le_rfl

/-- A natural-number-valued process is strongly predictable for the filtration of measurable
coin tosses exactly when its initial value factors through the empty history and its value at
time `n + 1` depends only on the first `n` tosses. -/
theorem isStronglyPredictable_coinTossFiltration_iff (hD : ∀ n, Measurable (D n))
    {H : ℕ → Ω → ℕ} :
    IsStronglyPredictable (coinTossFiltration hD) H ↔
      (H 0).FactorsThrough (coinTossHistory D 0) ∧
        ∀ n, (H (n + 1)).FactorsThrough (coinTossHistory D n) := by
  have slice (n : ℕ) (g : Ω → ℕ) :
      StronglyMeasurable[coinTossFiltration hD n] g ↔
        g.FactorsThrough (coinTossHistory D n) := by
    rw [coinTossFiltration_apply]
    exact stronglyMeasurable_iff_measurable.trans Measurable.iff_factorsThrough_of_finite
  rw [IsStronglyPredictable.iff_measurable_add_one]
  exact and_congr (slice 0 (H 0)) (forall_congr' fun n ↦ slice n (H (n + 1)))

end ProbabilityTheory

public section

open MeasureTheory

namespace ProbabilityTheory

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {T : Type v} [LinearOrder T]
variable {E : Type w} [mE : MeasurableSpace E]

/-- The event that a process realizes the prescribed finite history `states` at the times
`times`. -/
@[expose] def finiteHistoryEvent {n : ℕ} (X : T → Ω → E) (times : Fin (n + 1) → T)
    (states : Fin (n + 1) → E) : Set Ω :=
  {ω | ∀ k, X (times k) ω = states k}

/-- `finiteHistoryEvent X times states` is the singleton fiber of the
history tuple `ω ↦ (k ↦ X (times k) ω)`. -/
lemma finiteHistoryEvent_eq_preimage_historyTuple {n : ℕ} (X : T → Ω → E)
    (times : Fin (n + 1) → T) (states : Fin (n + 1) → E) :
    finiteHistoryEvent X times states = (fun ω k ↦ X (times k) ω) ⁻¹' {states} := by
  -- Proof comment: prescribing the whole finite history is exactly requiring the history tuple to
  -- hit the singleton value `states`.
  ext ω
  simp [finiteHistoryEvent, funext_iff]

omit [MeasurableSpace Ω] in
/-- The finite-history tuple is measurable with respect to the generated
filtration at its terminal time. -/
lemma historyTuple_comap_le_generatedFiltrationSpace {n : ℕ} (X : T → Ω → E)
    (times : Fin (n + 1) → T) (htimes : StrictMono times) :
    MeasurableSpace.comap (fun ω k ↦ X (times k) ω) inferInstance ≤
      generatedFiltrationSpace X (times (Fin.last n)) := by
  -- Proof comment: every coordinate of the history tuple comes from a time at most the terminal
  -- time `times (Fin.last n)`, so the tuple is measurable for that generated filtration.
  have hmeas :
      Measurable[generatedFiltrationSpace X (times (Fin.last n))]
        (fun ω k ↦ X (times k) ω) := by
    refine @Measurable.of_eval Ω (Fin (n + 1)) (fun _ ↦ E)
      (generatedFiltrationSpace X (times (Fin.last n))) (fun _ ↦ mE) _ fun k ↦ ?_
    refine measurable_iff_comap_le.mpr ?_
    exact le_iSup_of_le (times k) <| le_iSup_of_le
      (htimes.monotone (Fin.le_last k)) le_rfl
  exact hmeas.comap_le

/-- A finite-history atom is measurable once every process coordinate is
measurable. -/
lemma measurableSet_finiteHistoryEvent {n : ℕ} (X : T → Ω → E)
    [MeasurableSingletonClass E]
    (times : Fin (n + 1) → T) (states : Fin (n + 1) → E) (hX : ∀ t, Measurable (X t)) :
    MeasurableSet (finiteHistoryEvent X times states) := by
  -- Proof comment: the history event is the preimage of the measurable singleton `{states}`
  -- under the finite intersection of coordinate singleton fibers.
  simpa only [finiteHistoryEvent, Set.ofPred_forall, Set.preimage, Set.mem_singleton_iff] using
    MeasurableSet.iInter fun k ↦ (hX (times k)) (measurableSet_singleton (states k))

/-- Every finite-history atom lies inside the fiber of its terminal
observed state. -/
lemma finiteHistoryEvent_subset_terminalFiber {n : ℕ} (X : T → Ω → E)
    (times : Fin (n + 1) → T) (states : Fin (n + 1) → E) :
    finiteHistoryEvent X times states ⊆
      {ω | X (times (Fin.last n)) ω = states (Fin.last n)} := by
  -- Proof comment: any realization of the whole history in particular realizes the terminal
  -- coordinate of that history.
  intro ω hω
  exact hω (Fin.last n)

/-- Intersecting a finite-history event with the present-state fiber
`{X s = j}` appends the observation `(s, j)` to the history. -/
lemma finiteHistoryEvent_inter_present_eq_snoc {n : ℕ} (X : T → Ω → E)
    (times : Fin (n + 1) → T) (states : Fin (n + 1) → E) (s : T) (j : E) :
    finiteHistoryEvent X times states ∩ {ω | X s ω = j} =
      finiteHistoryEvent X (Fin.snoc times s) (Fin.snoc states j) := by
  -- Proof comment: intersecting with the present-state fiber appends one more coordinate
  -- condition to the existing finite history.
  ext ω
  constructor
  · rintro ⟨hω, hsω⟩ k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
    · simpa [Fin.snoc_castSucc] using hω k'
    · simpa [Fin.snoc_last] using hsω
  · intro hω
    refine ⟨?_, ?_⟩
    · intro k
      simpa [Fin.snoc_castSucc] using hω k.castSucc
    · simpa [Fin.snoc_last] using hω (Fin.last (n + 1))

/-- A history atom can be partitioned by the present-state fibers at time
`s`. -/
lemma finiteHistoryEvent_eq_iUnion_presentSlices {n : ℕ} (X : T → Ω → E)
    (times : Fin (n + 1) → T) (states : Fin (n + 1) → E) (s : T) :
    finiteHistoryEvent X times states =
      ⋃ j : E, finiteHistoryEvent X times states ∩ {ω | X s ω = j} := by
  -- Proof comment: every realization belongs to the slice determined by its present state, and
  -- every such slice is contained in the original history event.
  ext ω
  constructor
  · intro hω
    refine Set.mem_iUnion.2 ⟨X s ω, ?_⟩
    exact ⟨hω, rfl⟩
  · intro hω
    rcases Set.mem_iUnion.1 hω with ⟨j, hj⟩
    exact hj.1

end ProbabilityTheory

end

public section

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]
variable {Ω : Type*}

section

variable [MeasurableSpace Ω]

/-- A finite history tuple is measurable once each sampled coordinate is
measurable. -/
lemma measurable_historyTuple {n : ℕ}
    (X : ℕ → Ω → E) (times : Fin (n + 1) → ℕ)
    (hX : ∀ t : ℕ, Measurable (X t)) :
    Measurable (fun ω k ↦ X (times k) ω) := by
  -- Proof comment: measurability on a finite product space is coordinatewise.
  refine Measurable.of_eval fun k ↦ ?_
  exact hX (times k)

end

/-- Splitting a successor tuple at its last coordinate is a measurable
equivalence with the prefix tuple and the terminal state. -/
@[expose] noncomputable def succTupleEquiv (m : ℕ) :
    (Fin (m + 2) → E) ≃ᵐ (Fin (m + 1) → E) × E :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) (Fin.last (m + 1))).trans
    MeasurableEquiv.prodComm

/-- The measurable split `succTupleEquiv` records a successor tuple by its prefix and last
coordinate. -/
@[simp] lemma succTupleEquiv_apply
    (m : ℕ) (z : Fin (m + 2) → E) :
    succTupleEquiv (E := E) m z =
      ((fun i ↦ z i.castSucc), z (Fin.last (m + 1))) := by
  refine Prod.ext ?_ ?_
  · funext i
    change
      (MeasurableEquiv.prodComm
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) (Fin.last (m + 1))) z)).1 i =
        z i.castSucc
    rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_last]
    rfl
  · change
      (MeasurableEquiv.prodComm
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) (Fin.last (m + 1))) z)).2 =
        z (Fin.last (m + 1))
    rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_last]
    rfl

/-- The inverse of `succTupleEquiv` glues a prefix tuple and a last
state into the full successor tuple. -/
@[simp] lemma succTupleEquiv_symm_apply
    (m : ℕ) (z : (Fin (m + 1) → E) × E) :
    (succTupleEquiv (E := E) m).symm z = Fin.snoc z.1 z.2 := by
  have hsplit :
      z =
        ((fun i ↦ (succTupleEquiv (E := E) m).symm z i.castSucc),
          (succTupleEquiv (E := E) m).symm z (Fin.last (m + 1))) := by
    simpa using
      (succTupleEquiv_apply (E := E) m ((succTupleEquiv (E := E) m).symm z))
  have hcastSucc :
      ∀ j : Fin (m + 1), (succTupleEquiv (E := E) m).symm z j.castSucc = z.1 j := by
    intro j
    exact congrFun (congrArg Prod.fst hsplit.symm) j
  have hlast :
      (succTupleEquiv (E := E) m).symm z (Fin.last (m + 1)) = z.2 := by
    exact congrArg Prod.snd hsplit.symm
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simpa using hcastSucc j
  · simpa using hlast

/-- A measurable event in the prefix tuple is measurable with respect
to the generated filtration at the predecessor time. -/
lemma prefixTuple_preimage_measurable_generatedFiltration
    {X : ℕ → Ω → E} {m : ℕ} (times : Fin (m + 2) → ℕ) (htimes : StrictMono times)
    {B : Set (Fin (m + 1) → E)} (hB : MeasurableSet B) :
    let prefixTimes : Fin (m + 1) → ℕ := fun i ↦ times i.castSucc
    let prefixTuple : Ω → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
    let sPrev : ℕ := prefixTimes (Fin.last m)
    MeasurableSet[generatedFiltrationSpace X sPrev] (prefixTuple ⁻¹' B) := by
  let prefixTimes : Fin (m + 1) → ℕ := fun i ↦ times i.castSucc
  let prefixTuple : Ω → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
  let sPrev : ℕ := prefixTimes (Fin.last m)
  have hprefixTimes : StrictMono prefixTimes := by
    intro i j hij
    exact htimes (by simpa using hij)
  have hprefixMeas :
      Measurable[generatedFiltrationSpace X sPrev] prefixTuple := by
    -- Proof comment: the prefix tuple is a finite history tuple, so the earlier
    -- `historyTuple_comap_le_generatedFiltrationSpace` bridge makes it measurable for the
    -- generated filtration at the predecessor time.
    refine Measurable.of_comap_le ?_
    simpa [prefixTimes, prefixTuple, sPrev] using
      (historyTuple_comap_le_generatedFiltrationSpace X prefixTimes hprefixTimes)
  -- Proof comment: measurability of the tuple map transfers measurable events on the tuple
  -- space back to measurable history events.
  simpa [prefixTuple] using hprefixMeas hB

end ProbabilityTheory

end
