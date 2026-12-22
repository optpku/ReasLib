/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Notation

public import ReasLib.Probability.Process.FiniteHistory
public import ReasLib.Probability.ConditionalProbability
public import ReasLib.MeasureTheory.Function.ConditionalExpectation.Partition

/-!
# The Markov property and finite histories

The Markov property for an adapted process says that the conditional
probability of a future state event given the filtration at the present
time agrees almost surely with the conditional probability given the
present state. For a countable state space with measurable singletons,
the property for the natural history is equivalent to the corresponding
singleton conditional probability identities on finite histories of
positive probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

universe u v w

section

variable {ι : Type u} [Preorder ι]
variable {Ω : Type v} [mΩ : MeasurableSpace Ω]
variable {E : Type w} [mE : MeasurableSpace E]

/-- Under a probability measure `μ`, a process `X` has the Markov property with respect to a
filtration `ℱ` if it is adapted to `ℱ` and, for each measurable set `A` and all times `s ≤ t`,
the conditional probability of `{ω | X t ω ∈ A}` given `ℱ s` agrees almost surely with its
conditional probability given the present state `X s`. -/
@[expose] def HasMarkovProperty (ℱ : Filtration ι mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → E) : Prop :=
  Adapted ℱ X ∧
    ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ ⦃s t : ι⦄, s ≤ t →
      μ⟦X t ⁻¹' A | ℱ s⟧ =ᵐ[μ]
        μ⟦X t ⁻¹' A | MeasurableSpace.comap (X s) mE⟧

/-- A process with the Markov property relative to `ℱ` is adapted to `ℱ`. -/
theorem HasMarkovProperty.adapted {ℱ : Filtration ι mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → E} (h : HasMarkovProperty ℱ μ X) :
    Adapted ℱ X :=
  h.1

/-- At each time `t`, a process with the Markov property is measurable from the ambient
measurable space on the sample space to the state space. -/
theorem HasMarkovProperty.measurable {ℱ : Filtration ι mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → E} (h : HasMarkovProperty ℱ μ X) (t : ι) :
    Measurable (X t) :=
  h.adapted.measurable

/-- The Markov property relative to `ℱ` unfolds to adaptedness together with the almost-sure
conditional-probability identity for each measurable state event and all times `s ≤ t`. -/
theorem hasMarkovProperty_iff (ℱ : Filtration ι mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → E) :
    HasMarkovProperty ℱ μ X ↔
      Adapted ℱ X ∧
        ∀ ⦃A : Set E⦄, MeasurableSet A → ∀ ⦃s t : ι⦄, s ≤ t →
          μ⟦X t ⁻¹' A | ℱ s⟧ =ᵐ[μ]
            μ⟦X t ⁻¹' A | MeasurableSpace.comap (X s) mE⟧ :=
  Iff.rfl

end

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {T : Type v} [LinearOrder T]
variable {E : Type w} [mE : MeasurableSpace E]

/-- A process has the natural Markov property under `μ` if every
coordinate is measurable and, for each measurable one-time future event, conditioning on the
whole history up to `s` agrees almost surely with conditioning only on the present state `X s`. -/
@[expose] def HasNaturalMarkovProperty
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E) : Prop :=
  (∀ t : T, Measurable (X t)) ∧
    ∀ ⦃s u : T⦄, s ≤ u → ∀ ⦃A : Set E⦄, MeasurableSet A →
      μ⟦X u ⁻¹' A | generatedFiltrationSpace X s⟧ =ᵐ[μ]
        μ⟦X u ⁻¹' A | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧

/-- For every strictly increasing finite history with positive probability, the conditional probability of the
future state depends only on the last observed state. -/
@[expose] def HasFiniteHistoryMarkovProperty (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : T → Ω → E) : Prop :=
  (∀ t, Measurable (X t)) ∧
    ∀ {n : ℕ} (times : Fin (n + 1) → T), StrictMono times → ∀ {t : T}, times (Fin.last n) < t →
      ∀ (states : Fin (n + 1) → E) (i : E),
        0 < μ (finiteHistoryEvent X times states) →
          μ[{ω | X t ω = i} | finiteHistoryEvent X times states] =
            μ[{ω | X t ω = i} | {ω | X (times (Fin.last n)) ω = states (Fin.last n)}]

omit mΩ mE in
/-- For a fixed past time `r ≤ s`, the family consisting of `∅` together
with the singleton fibers `{ω | X r ω = j}` is a `π`-system. -/
private lemma isPiSystem_insert_empty_singletonFibers (X : T → Ω → E) {s : T}
    (r : {r : T // r ≤ s}) :
    IsPiSystem (insert ∅ (Set.range fun j : E ↦ {ω | X r.1 ω = j})) := by
  -- Proof comment: two singleton fibers either coincide, giving the same fiber, or are disjoint,
  -- giving the explicitly inserted empty set.
  intro A hA B hB hAB
  rcases hA with rfl | ⟨i, rfl⟩
  · simp
  · rcases hB with rfl | ⟨j, rfl⟩
    · simp [Set.inter_comm]
    · by_cases hij : i = j
      · subst hij
        refine Or.inr ?_
        exact ⟨i, by ext ω; simp⟩
      · refine Or.inl ?_
        ext ω
        constructor
        · intro hω
          rcases hω with ⟨hi, hj⟩
          exact (hij (hi.symm.trans hj)).elim
        · intro hω
          exact False.elim hω

omit mΩ mE in
/-- Every element of the generated past singleton-fiber `π`-system is
either empty or a finite intersection of singleton fibers over finitely many past times. -/
private lemma mem_pastSingletonFiberPiSystem_elim (hE : Nonempty E) (X : T → Ω → E) (s : T) {D : Set Ω}
    (hD :
      D ∈ generatePiSystem
        (⋃ r : {r : T // r ≤ s},
          insert ∅ (Set.range fun j : E ↦ {ω | X r.1 ω = j}))) :
    D = ∅ ∨
      ∃ S : Finset {r : T // r ≤ s}, ∃ ξ : {r : T // r ≤ s} → E,
        D = ⋂ r ∈ S, {ω | X r.1 ω = ξ r} := by
  classical
  have hPi :
      ∀ r : {r : T // r ≤ s},
        IsPiSystem (insert ∅ (Set.range fun j : E ↦ {ω | X r.1 ω = j})) :=
    fun r ↦ isPiSystem_insert_empty_singletonFibers X r
  rcases
      @mem_generatePiSystem_iUnion_elim Ω {r : T // r ≤ s}
        (fun r : {r : T // r ≤ s} ↦
          insert ∅ (Set.range fun j : E ↦ {ω | X r.1 ω = j}))
        hPi D hD with
    ⟨S, F, hEq, hF⟩
  by_cases hEmpty : ∃ r ∈ S, F r = ∅
  · left
    rcases hEmpty with ⟨r, hrS, hrEmpty⟩
    ext ω
    constructor
    · intro hω
      have hω' : ω ∈ ⋂ b ∈ S, F b := by simpa [hEq] using hω
      have hFr : ω ∈ F r := by
        have hω'' : ∀ a (ha : a ≤ s), ⟨a, ha⟩ ∈ S → ω ∈ F ⟨a, ha⟩ := by
          simpa [Set.mem_iInter] using hω'
        exact hω'' r.1 r.2 hrS
      simp [hrEmpty] at hFr
    · intro hω
      simp at hω
  · right
    have hRange :
        ∀ r ∈ S, ∃ j : E, F r = {ω | X r.1 ω = j} := by
      intro r hrS
      rcases hF r hrS with hr | hr
      · exact False.elim (hEmpty ⟨r, hrS, hr⟩)
      · rcases hr with ⟨j, hj⟩
        exact ⟨j, hj.symm⟩
    let ξ : {r : T // r ≤ s} → E := fun r ↦
      if hrS : r ∈ S then Classical.choose (hRange r hrS) else Classical.choice hE
    have hξ :
        ∀ r ∈ S, F r = {ω | X r.1 ω = ξ r} := by
      intro r hrS
      have hchoice := Classical.choose_spec (hRange r hrS)
      have hξr : ξ r = Classical.choose (hRange r hrS) := by
        simp [ξ, hrS]
      rw [hξr]
      exact hchoice
    refine ⟨S, ξ, ?_⟩
    ext ω
    constructor
    · intro hω
      have hω' : ω ∈ ⋂ b ∈ S, F b := by simpa [hEq] using hω
      have hω'' : ∀ r, r ∈ S → ω ∈ F r := by
        intro r hrS
        have hω''' : ∀ a (ha : a ≤ s), ⟨a, ha⟩ ∈ S → ω ∈ F ⟨a, ha⟩ := by
          simpa [Set.mem_iInter] using hω'
        exact hω''' r.1 r.2 hrS
      have : ∀ r, r ∈ S → X r.1 ω = ξ r := by
        intro r hrS
        simpa [hξ r hrS] using hω'' r hrS
      simpa [Set.mem_iInter] using this
    · intro hω
      have hω' : ∀ r, r ∈ S → X r.1 ω = ξ r := by
        simpa [Set.mem_iInter] using hω
      have : ∀ r, r ∈ S → ω ∈ F r := by
        intro r hrS
        simpa [hξ r hrS] using hω' r hrS
      have hmem : ω ∈ ⋂ b ∈ S, F b := by
        simpa [Set.mem_iInter] using this
      simpa [hEq] using hmem

omit mΩ mE in
/-- A finite intersection of singleton fibers over past times is either
`Set.univ` (for the empty intersection) or one finite-history event in increasing time order. -/
private lemma pastSingletonFiberInter_eq_univ_or_finiteHistoryEvent (hE : Nonempty E) (X : T → Ω → E) {s : T}
    (S : Finset {r : T // r ≤ s}) (ξ : {r : T // r ≤ s} → E) :
    (⋂ r ∈ S, {ω | X r.1 ω = ξ r}) = Set.univ ∨
      ∃ n : ℕ, ∃ times : Fin (n + 1) → T, StrictMono times ∧
        ∃ states : Fin (n + 1) → E,
          times (Fin.last n) ≤ s ∧
            (⋂ r ∈ S, {ω | X r.1 ω = ξ r}) = finiteHistoryEvent X times states := by
  classical
  by_cases hS : S = ∅
  · left
    subst hS
    ext ω
    simp
  · right
    have hcardPos : 0 < S.card :=
      Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.mpr hS)
    let e :
        Fin (Nat.succ (S.card - 1)) ≃o ↥S :=
      S.orderIsoOfFin (Nat.succ_pred_eq_of_pos hcardPos).symm
    let times : Fin (Nat.succ (S.card - 1)) → T := fun k ↦ (e k).1.1
    let states : Fin (Nat.succ (S.card - 1)) → E := fun k ↦ ξ (e k).1
    refine ⟨S.card - 1, times, ?_, states, ?_, ?_⟩
    · -- Proof comment: the order is inherited from the order isomorphism enumerating `S`.
      intro i j hij
      exact (e.strictMono hij : (e i).1 < (e j).1)
    · -- Proof comment: the last enumerated time still lies in the past-time subtype `{r // r ≤ s}`.
      exact (e (Fin.last (S.card - 1))).1.2
    · -- Proof comment: the finite intersection is exactly the finite-history atom indexed by the
      -- increasing enumeration of `S`.
      ext ω
      constructor
      · intro hω
        have hω' : ∀ r, r ∈ S → X r.1 ω = ξ r := by
          simpa [Set.mem_iInter] using hω
        intro k
        exact hω' ((e k).1) ((e k).2)
      · intro hω
        have hω' : ∀ k, X (times k) ω = states k := hω
        have : ∀ r, r ∈ S → X r.1 ω = ξ r := by
          intro r hrS
          obtain ⟨k, hk⟩ := e.surjective ⟨r, hrS⟩
          have hk' : (e k).1 = r := by
            simpa using congrArg Subtype.val hk
          simpa [times, states, hk'] using hω' k
        simpa [Set.mem_iInter] using this

omit [LinearOrder T] in
/-- Integrating the `σ(X s)`-conditional expectation of a future event
over a measurable subset of the fiber `{X s = j}` collapses to the fiberwise conditional
probability times the mass of that subset. -/
private lemma condExp_futureEvent_eq_condProb_on_presentFiber [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E)
    {s t : T} (hXs : Measurable (X s)) (hXt : Measurable (X t))
    {A : Set E} (hA : MeasurableSet A) (j : E) {C : Set Ω} (hC : MeasurableSet C)
    (hCsub : C ⊆ {ω | X s ω = j}) :
    (∫ ω in C, (μ⟦X t ⁻¹' A | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ) =
      μ.real C * (μ[|{ω | X s ω = j}]).real (X t ⁻¹' A) := by
  let B : E → Set Ω := fun i ↦ X s ⁻¹' ({i} : Set E)
  let event : Set Ω := X t ⁻¹' A
  have hEvent : MeasurableSet event := by
    simpa [event] using hXt hA
  have hEventInt : Integrable (event.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hEvent
  have hPartition :
      μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧ =ᵐ[μ]
        fun ω ↦
          ∑' i, (B i).indicator
            (fun _ ↦ ⨍ x in B i, event.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) ω := by
    -- Rewrite `σ(X s)` using its countable singleton-fiber partition.
    simpa [event, B, MeasurableSpace.comap_eq_generateFrom_singletonFibers (X s),
      Set.preimage, Set.mem_singleton_iff] using
      (condExp_generateFrom_ae_eq_countable_partition_formula
        μ B
        (fun i ↦ by simpa [B] using hXs (measurableSet_singleton i))
        (fun i k hik ↦ by
          refine Set.disjoint_left.2 ?_
          intro ω hωi hωk
          exact hik (hωi.symm.trans hωk))
        (by
          ext ω
          simp [B])
        hEventInt)
  have hCollapse :
      ∀ᵐ ω ∂μ,
        ω ∈ C →
          (∑' i, (B i).indicator
              (fun _ ↦ ⨍ x in B i, event.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) ω) =
            ⨍ x in B j, event.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    -- Proof comment: on `C`, the point lies in the `j`-th singleton fiber, so every other atom
    -- in the partition formula vanishes.
    filter_upwards with ω hωC
    have hωj : ω ∈ B j := by
      simpa [B] using hCsub hωC
    rw [tsum_eq_single j]
    · simp [B, hωj]
    · intro i hij
      have hωi : ω ∉ B i := by
        intro hωi
        have hωi' : X s ω = i := by
          simpa [B] using hωi
        have hωj' : X s ω = j := by
          simpa [B] using hωj
        exact hij (hωi'.symm.trans hωj')
      simp [B, hωi]
  calc
    ∫ ω in C, (μ⟦X t ⁻¹' A | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ
        =
          ∫ ω in C,
            (∑' i, (B i).indicator
              (fun _ ↦ ⨍ x in B i, event.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) ω) ∂μ := by
            exact setIntegral_congr_ae hC (hPartition.mono fun _ hω _ ↦ hω)
    _ = ∫ ω in C, (⨍ x in B j, event.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) ∂μ := by
          exact setIntegral_congr_ae hC hCollapse
    _ = μ.real C * (⨍ x in B j, event.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ = μ.real C * (μ[|B j]).real event := by
          rw [setAverage_indicator_eq_condReal μ hEvent]
    _ = μ.real C * (μ[|{ω | X s ω = j}]).real (X t ⁻¹' A) := by
          rfl

/-- On a positive-probability finite-history atom, the finite-history Markov property determines the full conditional law of `X u` on every measurable set
`A ⊆ E`. -/
lemma finiteHistory_conditionalProb_eq_present_of_measurableSet
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E)
    (hFin : HasFiniteHistoryMarkovProperty μ X)
    {n : ℕ} (times : Fin (n + 1) → T) (htimes : StrictMono times) {u : T}
    (htu : times (Fin.last n) < u) (states : Fin (n + 1) → E)
    {A : Set E} (hA : MeasurableSet A)
    (hμHist : 0 < μ (finiteHistoryEvent X times states)) :
    μ[X u ⁻¹' A | finiteHistoryEvent X times states] =
      μ[X u ⁻¹' A | {ω | X (times (Fin.last n)) ω = states (Fin.last n)}] := by
  -- Proof comment: compare the conditioned laws of `X u` on the countable state space `E`; the
  -- singleton-state hypothesis from `hFin` identifies every singleton mass of those laws.
  let H : Set Ω := finiteHistoryEvent X times states
  let F : Set Ω := {ω | X (times (Fin.last n)) ω = states (Fin.last n)}
  let νH : Measure E := (μ[|H]).map (X u)
  let νF : Measure E := (μ[|F]).map (X u)
  have hXu : Measurable (X u) := hFin.1 u
  have hMapEq : νH = νF := by
    -- Proof comment: on a countable state space, equality of measures is determined by
    -- singleton masses, which are exactly the singleton conditional probabilities from `hFin`.
    apply (MeasureTheory.ext_iff_measureReal_singleton).2
    intro i
    rw [MeasureTheory.map_measureReal_apply hXu (measurableSet_singleton i)]
    rw [MeasureTheory.map_measureReal_apply hXu (measurableSet_singleton i)]
    simpa [H, F, MeasureTheory.measureReal_def, Set.preimage, Set.mem_singleton_iff] using
      congrArg ENNReal.toReal (hFin.2 times htimes htu states i hμHist)
  -- Proof comment: evaluate the now-equal conditioned laws on the measurable event `A`.
  have hApplyEq : νH A = νF A := by
    exact congrArg (fun ν : Measure E ↦ ν A) hMapEq
  simpa [νH, νF, H, F, Measure.map_apply hXu hA] using hApplyEq

omit [LinearOrder T] in
/-- The present-fiber set-integral identity specializes to singleton
future events. -/
private lemma condExp_singletonFutureEvent_eq_condProb_on_presentFiber
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E)
    {s t : T} (hXs : Measurable (X s)) (hXt : Measurable (X t)) (i j : E)
    {C : Set Ω} (hC : MeasurableSet C) (hCsub : C ⊆ {ω | X s ω = j}) :
    (∫ ω in C, (μ⟦{ω | X t ω = i} | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ) =
      μ.real C * (μ[|{ω | X s ω = j}]).real {ω | X t ω = i} := by
  -- Proof comment: this is the singleton specialization of the measurable-set present-fiber
  -- integral identity.
  simpa only [Set.preimage, Set.mem_singleton_iff] using
    condExp_futureEvent_eq_condProb_on_presentFiber
      μ X hXs hXt (measurableSet_singleton i) j hC hCsub

/-- The natural Markov property implies the finite-history conditional
probability identity. -/
lemma hasFiniteHistoryMarkovProperty_of_hasNaturalMarkovProperty
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E)
    (hNat : HasNaturalMarkovProperty μ X) :
    HasFiniteHistoryMarkovProperty μ X := by
  refine ⟨hNat.1, ?_⟩
  intro n times htimes t hlt states i hμHist
  let s : T := times (Fin.last n)
  let H : Set Ω := finiteHistoryEvent X times states
  let F : Set Ω := {ω | X s ω = states (Fin.last n)}
  let event : Set Ω := X t ⁻¹' ({i} : Set E)
  have hHmeas : MeasurableSet H := by
    simpa [H] using measurableSet_finiteHistoryEvent X times states hNat.1
  have hEvent : MeasurableSet event := by
    simpa [event] using hNat.1 t (measurableSet_singleton i)
  have hEventInt : Integrable (event.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hEvent
  have hmPast : generatedFiltrationSpace X s ≤ ‹MeasurableSpace Ω› := by
    exact generatedFiltrationSpace_le_ambient X hNat.1 s
  have hHpast : MeasurableSet[generatedFiltrationSpace X s] H := by
    -- Proof comment: the finite-history atom is measurable for the generated history at its
    -- terminal time because it is the preimage of a singleton under the history tuple.
    have hTupleMeas :
        Measurable[generatedFiltrationSpace X s] (fun ω k ↦ X (times k) ω) := by
      rw [measurable_iff_comap_le]
      simpa [s] using
        historyTuple_comap_le_generatedFiltrationSpace X times htimes
    simpa [H, finiteHistoryEvent_eq_preimage_historyTuple] using
      hTupleMeas (measurableSet_singleton states)
  have hNatEvent :
      μ⟦event | generatedFiltrationSpace X s⟧ =ᵐ[μ]
        μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧ := by
    -- Proof comment: specialize the natural Markov property to the singleton future event.
    simpa [s, event] using
      hNat.2 (le_of_lt hlt) (measurableSet_singleton i)
  have hHsub : H ⊆ F := by
    simpa [H, F, s] using finiteHistoryEvent_subset_terminalFiber X times states
  have hPresentIntegral :
      ∫ ω in H, (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ =
        μ.real H * (μ[|F]).real event := by
    -- Proof comment: on the history atom, the present-state conditional expectation is constant
    -- because the whole atom sits inside the terminal-state fiber.
    simpa [H, F, s, event, Set.preimage, Set.mem_singleton_iff] using
      condExp_singletonFutureEvent_eq_condProb_on_presentFiber
        μ X (hNat.1 s) (hNat.1 t) i (states (Fin.last n)) hHmeas hHsub
  have hEventIntegral :
      ∫ ω in H, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ =
        μ.real H * (μ[|H]).real event := by
    -- Proof comment: the indicator integral on the history atom is the atom mass times the
    -- conditional probability on that atom.
      have hAverage :
          μ.real H • ⨍ ω in H, event.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
            ∫ ω in H, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
        exact MeasureTheory.measure_smul_setAverage
          (event.indicator (fun _ ↦ (1 : ℝ))) (measure_ne_top μ H)
      calc
        ∫ ω in H, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ
            = μ.real H * ⨍ ω in H, event.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
                rw [← hAverage, smul_eq_mul]
      _ = μ.real H * (μ[|H]).real event := by
            rw [setAverage_indicator_eq_condReal μ hEvent]
  have hRealEq : (μ[|H]).real event = (μ[|F]).real event := by
    have hHrealPos : 0 < μ.real H := by
      exact ENNReal.toReal_pos (ne_of_gt hμHist) (measure_ne_top μ H)
    apply mul_left_cancel₀ hHrealPos.ne'
    calc
      μ.real H * (μ[|H]).real event
          = ∫ ω in H, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := hEventIntegral.symm
      _ = ∫ ω in H, (μ⟦event | generatedFiltrationSpace X s⟧) ω ∂μ := by
            symm
            exact MeasureTheory.setIntegral_condExp hmPast hEventInt hHpast
      _ = ∫ ω in H, (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ := by
            exact setIntegral_congr_ae hHmeas (hNatEvent.mono fun _ hω _ ↦ hω)
      _ = μ.real H * (μ[|F]).real event := hPresentIntegral
  have hMeasureEq :
      μ[event | H] = μ[event | F] := by
    have hMeasureEq' : (μ[|H]) event = (μ[|F]) event := by
      exact (MeasureTheory.measureReal_eq_measureReal_iff).mp hRealEq
    simpa using hMeasureEq'
  simpa [H, F, s, event, Set.preimage, Set.mem_singleton_iff] using hMeasureEq

/-- Appending a later observation preserves strict monotonicity of the
time index. -/
private lemma strictMono_snoc_of_last_lt {n : ℕ} {times : Fin (n + 1) → T}
    (htimes : StrictMono times) {s : T} (hs : times (Fin.last n) < s) :
    StrictMono (Fin.snoc times s) := by
  -- Proof comment: the old coordinates keep their strict order, and the new last coordinate is
  -- strictly larger than the previous terminal one.
  intro i j hij
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · simpa using htimes hij
    · exact False.elim ((not_lt_of_ge (Fin.castSucc_lt_last j').le) hij)
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · simpa [Fin.snoc_castSucc, Fin.snoc_last] using
        (lt_of_le_of_lt (htimes.monotone (Fin.le_last i')) hs)
    · exact (lt_irrefl _ hij).elim

/-- If a finite history already ends at time `s`, then the
`σ(X s)`-conditional expectation of the future event has the correct set integral on that history
atom. -/
private lemma futureEvent_setIntegral_eq_onTerminalHistory
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E)
    (hFin : HasFiniteHistoryMarkovProperty μ X)
    {n : ℕ} (times : Fin (n + 1) → T) (htimes : StrictMono times) {s u : T}
    (hlast : times (Fin.last n) = s) (hsu : s < u) (states : Fin (n + 1) → E)
    {A : Set E} (hA : MeasurableSet A) :
    (∫ ω in finiteHistoryEvent X times states,
        (μ⟦X u ⁻¹' A | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ) =
      ∫ ω in finiteHistoryEvent X times states,
        (X u ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  let H : Set Ω := finiteHistoryEvent X times states
  let F : Set Ω := {ω | X s ω = states (Fin.last n)}
  let event : Set Ω := X u ⁻¹' A
  have hHmeas : MeasurableSet H := by
    simpa [H] using measurableSet_finiteHistoryEvent X times states hFin.1
  have hEvent : MeasurableSet event := by
    simpa [event] using hFin.1 u hA
  have hHsub : H ⊆ F := by
    simpa [H, F, hlast] using finiteHistoryEvent_subset_terminalFiber X times states
  by_cases hμHist0 : μ H = 0
  · -- Proof comment: on a null history atom both set integrals vanish.
    rw [MeasureTheory.setIntegral_measure_zero _ hμHist0,
      MeasureTheory.setIntegral_measure_zero _ hμHist0]
  · have hμHist : 0 < μ H := by
      simpa using (bot_lt_iff_ne_bot.mpr hμHist0)
    have hCond :
        μ[event | H] = μ[event | F] := by
      -- Proof comment: the measurable-set conditional law of `X u` depends only on the present
      -- state once the history atom has positive probability.
      simpa [H, F, event, hlast] using
        finiteHistory_conditionalProb_eq_present_of_measurableSet
          μ X hFin times htimes (by simpa [hlast] using hsu) states hA hμHist
    have hCondReal : (μ[|H]).real event = (μ[|F]).real event := by
      exact congrArg ENNReal.toReal hCond
    have hPresentIntegral :
        ∫ ω in H, (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ =
          μ.real H * (μ[|F]).real event := by
      -- Proof comment: the present-state conditional expectation is constant on the terminal
      -- history atom because that atom lies in one present-state fiber.
      simpa [H, F, event] using
        condExp_futureEvent_eq_condProb_on_presentFiber
          μ X (by simpa [← hlast] using hFin.1 (times (Fin.last n)))
          (hFin.1 u) hA (states (Fin.last n)) hHmeas hHsub
    have hEventIntegral :
        ∫ ω in H, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ =
          μ.real H * (μ[|H]).real event := by
      -- Proof comment: rewrite the indicator integral through the normalized average on `H`.
      have hAverage :
          μ.real H • ⨍ ω in H, event.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
            ∫ ω in H, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
        exact MeasureTheory.measure_smul_setAverage
          (event.indicator (fun _ ↦ (1 : ℝ))) (measure_ne_top μ H)
      calc
        ∫ ω in H, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ
            = μ.real H * ⨍ ω in H, event.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
                rw [← hAverage, smul_eq_mul]
        _ = μ.real H * (μ[|H]).real event := by
              rw [setAverage_indicator_eq_condReal μ hEvent]
    calc
      ∫ ω in finiteHistoryEvent X times states,
          (μ⟦X u ⁻¹' A | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ
          = μ.real H * (μ[|F]).real event := hPresentIntegral
      _ = μ.real H * (μ[|H]).real event := by rw [hCondReal.symm]
      _ = ∫ ω in H, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := hEventIntegral.symm
      _ = ∫ ω in finiteHistoryEvent X times states,
            (X u ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
              rfl

/-- Once a strict-before-`s` history slice is rewritten as an appended
history ending at `s`, the terminal-history integral identity applies directly. -/
private lemma futureEvent_setIntegral_eq_onHistorySlice
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E)
    (hFin : HasFiniteHistoryMarkovProperty μ X)
    {n : ℕ} (times : Fin (n + 1) → T) (htimes : StrictMono times) {s u : T}
    (hlast_lt : times (Fin.last n) < s) (hsu : s < u) (states : Fin (n + 1) → E)
    {A : Set E} (hA : MeasurableSet A) (j : E) :
    (∫ ω in finiteHistoryEvent X times states ∩ {ω | X s ω = j},
        (μ⟦X u ⁻¹' A | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ) =
      ∫ ω in finiteHistoryEvent X times states ∩ {ω | X s ω = j},
        (X u ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  -- Proof comment: rewrite the slice as the snoc-extended finite-history atom ending at `s`,
  -- then invoke the terminal-history integral identity on that appended history.
  simpa [finiteHistoryEvent_inter_present_eq_snoc] using
    futureEvent_setIntegral_eq_onTerminalHistory
      μ X hFin (Fin.snoc times s) (strictMono_snoc_of_last_lt htimes hlast_lt)
      (by simp [Fin.snoc_last]) hsu (Fin.snoc states j) hA

/-- The future-event conditional expectation and the future-event
indicator have the same set integral on every finite-history atom ending no later than `s`. -/
private lemma futureEvent_setIntegral_eq_onFiniteHistoryEvent
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E)
    (hFin : HasFiniteHistoryMarkovProperty μ X)
    {n : ℕ} (times : Fin (n + 1) → T) (htimes : StrictMono times) {s u : T}
    (hlast_le : times (Fin.last n) ≤ s) (hsu : s < u) (states : Fin (n + 1) → E)
    {A : Set E} (hA : MeasurableSet A) :
    (∫ ω in finiteHistoryEvent X times states,
        (μ⟦X u ⁻¹' A | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ) =
      ∫ ω in finiteHistoryEvent X times states,
        (X u ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  by_cases hlast : times (Fin.last n) = s
  · -- Proof comment: if the history already ends at `s`, this is the terminal-history case.
    exact futureEvent_setIntegral_eq_onTerminalHistory
      μ X hFin times htimes hlast hsu states hA
  · have hlast_lt : times (Fin.last n) < s := lt_of_le_of_ne hlast_le hlast
    let H : Set Ω := finiteHistoryEvent X times states
    let event : Set Ω := X u ⁻¹' A
    have hHmeas : MeasurableSet H := by
      simpa [H] using measurableSet_finiteHistoryEvent X times states hFin.1
    have hSliceMeas :
        ∀ j : E, MeasurableSet (H ∩ {ω | X s ω = j}) := by
      intro j
      exact hHmeas.inter (hFin.1 s (measurableSet_singleton j))
    have hSliceDisjoint :
        Pairwise fun i j : E ↦ Disjoint (H ∩ {ω | X s ω = i}) (H ∩ {ω | X s ω = j}) := by
      intro i j hij
      refine Set.disjoint_left.2 ?_
      intro ω hωi hωj
      exact hij (hωi.2.symm.trans hωj.2)
    have hCondInt :
        Integrable (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) μ := by
      simpa [event] using
        (integrable_condExp :
          Integrable (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) μ)
    have hEventMeas : MeasurableSet event := by
      simpa [event] using hFin.1 u hA
    have hEventInt : Integrable (event.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hEventMeas
    have hUnionEq : H = ⋃ j : E, H ∩ {ω | X s ω = j} := by
      simpa [H] using finiteHistoryEvent_eq_iUnion_presentSlices X times states s
    calc
      ∫ ω in finiteHistoryEvent X times states,
          (μ⟦X u ⁻¹' A | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ
          = ∫ ω in ⋃ j : E, H ∩ {ω | X s ω = j},
              (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ := by
              rw [← hUnionEq]
      _ = ∑' j : E,
            ∫ ω in H ∩ {ω | X s ω = j},
              (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ := by
            exact integral_iUnion hSliceMeas hSliceDisjoint
              (hCondInt.integrableOn.mono_set <| Set.iUnion_subset fun _ ↦ Set.subset_univ _)
      _ = ∑' j : E,
            ∫ ω in H ∩ {ω | X s ω = j},
              (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
            refine tsum_congr fun j ↦ ?_
            simpa [H, event] using
              futureEvent_setIntegral_eq_onHistorySlice
                μ X hFin times htimes hlast_lt hsu states hA j
      _ = ∫ ω in ⋃ j : E, H ∩ {ω | X s ω = j},
            (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
            symm
            exact integral_iUnion hSliceMeas hSliceDisjoint
              (hEventInt.integrableOn.mono_set <| Set.iUnion_subset fun _ ↦ Set.subset_univ _)
      _ = ∫ ω in finiteHistoryEvent X times states,
            (X u ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            rw [← hUnionEq]

/-- The finite-history conditional-probability identity implies the
natural Markov property once the past sigma-algebra is normalized to singleton-fiber history
atoms. -/
lemma hasNaturalMarkovProperty_of_hasFiniteHistoryMarkovProperty
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E)
    (hFin : HasFiniteHistoryMarkovProperty μ X) :
    HasNaturalMarkovProperty μ X := by
  classical
  rcases isEmpty_or_nonempty E with hE | hE
  · refine ⟨hFin.1, ?_⟩
    intro s u hsu A hA
    have hAempty : A = ∅ := by
      ext x
      exact (hE.false x).elim
    -- Proof comment: on an empty state space every measurable state event is empty, so both
    -- conditional expectations are almost surely the zero function.
    have hZero :
        μ[(fun _ : Ω ↦ (0 : ℝ)) | generatedFiltrationSpace X s] =ᵐ[μ]
          μ[(fun _ : Ω ↦ (0 : ℝ)) | MeasurableSpace.comap (X s) ‹MeasurableSpace E›] := by
      have hZeroLeft :
          μ[(fun _ : Ω ↦ (0 : ℝ)) | generatedFiltrationSpace X s] = 0 := by
        exact
          (MeasureTheory.condExp_zero :
            μ[(fun _ : Ω ↦ (0 : ℝ)) | generatedFiltrationSpace X s] = 0)
      have hZeroRight :
          μ[(fun _ : Ω ↦ (0 : ℝ)) | MeasurableSpace.comap (X s) ‹MeasurableSpace E›] = 0 := by
        exact
          (MeasureTheory.condExp_zero :
            μ[(fun _ : Ω ↦ (0 : ℝ)) | MeasurableSpace.comap (X s) ‹MeasurableSpace E›] = 0)
      exact Filter.EventuallyEq.of_eq (hZeroLeft.trans hZeroRight.symm)
    simp [hAempty, Set.preimage_empty]
  · refine ⟨hFin.1, ?_⟩
    intro s u hsu A hA
    by_cases hsu_eq : u = s
    · subst u
      let event : Set Ω := X s ⁻¹' A
      have hmPresent :
          MeasurableSpace.comap (X s) ‹MeasurableSpace E› ≤ ‹MeasurableSpace Ω› :=
        (hFin.1 s).comap_le
      have hmPast : generatedFiltrationSpace X s ≤ ‹MeasurableSpace Ω› := by
        exact generatedFiltrationSpace_le_ambient X hFin.1 s
      have hmPresentPast :
          MeasurableSpace.comap (X s) ‹MeasurableSpace E› ≤ generatedFiltrationSpace X s :=
        present_le_generatedFiltrationSpace X s
      have hEventPresent :
          MeasurableSet[MeasurableSpace.comap (X s) ‹MeasurableSpace E›] event := by
        exact MeasurableSpace.measurableSet_comap.2 ⟨A, hA, rfl⟩
      have hEventPast : MeasurableSet[generatedFiltrationSpace X s] event := by
        exact hmPresentPast event hEventPresent
      have hEventInt : Integrable (event.indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator (hmPresent event hEventPresent)
      -- Proof comment: when `u = s`, the future event is already measurable with respect to both
      -- sigma-algebras, so each conditional expectation equals the event indicator.
      have hPastEq :
          μ⟦event | generatedFiltrationSpace X s⟧ = event.indicator (fun _ ↦ (1 : ℝ)) := by
        exact
          MeasureTheory.condExp_of_stronglyMeasurable hmPast
            (stronglyMeasurable_const.indicator hEventPast) hEventInt
      have hPresentEq :
          μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧ =
            event.indicator (fun _ ↦ (1 : ℝ)) := by
        exact
          MeasureTheory.condExp_of_stronglyMeasurable hmPresent
            (stronglyMeasurable_const.indicator hEventPresent) hEventInt
      exact Filter.EventuallyEq.of_eq <| hPastEq.trans hPresentEq.symm
    · have hsu_lt : s < u := by
        exact lt_of_le_of_ne hsu (Ne.symm hsu_eq)
      let event : Set Ω := X u ⁻¹' A
      let pastSingletonFibers : Set (Set Ω) :=
        ⋃ r : {r : T // r ≤ s},
          insert ∅ (Set.range fun j : E ↦ {ω | X r.1 ω = j})
      have hmPast : generatedFiltrationSpace X s ≤ ‹MeasurableSpace Ω› := by
        exact generatedFiltrationSpace_le_ambient X hFin.1 s
      have hmPresent :
          MeasurableSpace.comap (X s) ‹MeasurableSpace E› ≤ ‹MeasurableSpace Ω› :=
        (hFin.1 s).comap_le
      have hmPresentPast :
          MeasurableSpace.comap (X s) ‹MeasurableSpace E› ≤ generatedFiltrationSpace X s :=
        present_le_generatedFiltrationSpace X s
      have hEvent : MeasurableSet event := by
        simpa [event] using hFin.1 u hA
      have hEventInt : Integrable (event.indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator hEvent
      have hCondInt :
          Integrable
            (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) μ := by
        simpa [event] using
          (integrable_condExp :
            Integrable
              (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) μ)
      have hGenerated :
          generatedFiltrationSpace X s =
            MeasurableSpace.generateFrom (generatePiSystem pastSingletonFibers) := by
        rw [generatedFiltrationSpace_eq_generateFromPastSingletonFiberEvents X s]
        rw [generateFrom_generatePiSystem_eq]
      -- Proof comment: identify the history conditional expectation by testing the candidate
      -- `μ⟦event | σ(X s)⟧` on all history-measurable sets and reducing the generator sets to
      -- finite-history atoms.
      refine
        (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hmPast hEventInt
          (fun C _ _ ↦ hCondInt.integrableOn)
          (fun C hC _ ↦ ?_) ?_).symm
      · refine
          MeasurableSpace.induction_on_inter hGenerated
            (isPiSystem_generatePiSystem pastSingletonFibers) ?_ ?_ ?_ ?_ C hC
        · simp
        · intro D hD
          rcases mem_pastSingletonFiberPiSystem_elim hE X s hD with hDempty |
              ⟨S, ξ, hDrepr⟩
          · subst hDempty
            simp
          · rcases pastSingletonFiberInter_eq_univ_or_finiteHistoryEvent hE X S ξ with hDuniv |
              ⟨n, times, htimes, states, hlast_le, hDhist⟩
            · have hDuniv' : D = Set.univ := hDrepr.trans hDuniv
              -- Proof comment: on the whole space, the integral identity is just the defining
              -- integral property of the present-state conditional expectation.
              calc
                ∫ ω in D,
                    (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ
                    = ∫ ω,
                        (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ := by
                          rw [hDuniv', MeasureTheory.setIntegral_univ]
                _ = ∫ ω, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
                      exact
                        MeasureTheory.integral_condExp hmPresent
                _ = ∫ ω in D, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
                      rw [hDuniv', MeasureTheory.setIntegral_univ]
            · have hDhist' : D = finiteHistoryEvent X times states := hDrepr.trans hDhist
              -- Proof comment: the generator normalization has reduced the test set to one
              -- finite-history atom, so the atomwise integral identity closes the basic case.
              simpa [event, hDhist'] using
                futureEvent_setIntegral_eq_onFiniteHistoryEvent
                  μ X hFin times htimes hlast_le hsu_lt states hA
        · intro D hDm hInd
          have hDmeas : MeasurableSet D := hmPast D hDm
          have hWhole :
              ∫ ω, (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ =
                ∫ ω, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
            exact
              MeasureTheory.integral_condExp hmPresent
          -- Proof comment: pass from a set to its complement by subtracting the already-known
          -- set integral from the whole-space identity for both functions.
          calc
            ∫ ω in Dᶜ,
                (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ
                = ∫ ω,
                    (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ -
                    ∫ ω in D,
                      (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ := by
                        exact
                          MeasureTheory.setIntegral_compl hDmeas hCondInt
            _ = ∫ ω, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ -
                  ∫ ω in D,
                    (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ := by
                    rw [hWhole]
            _ = ∫ ω, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ -
                  ∫ ω in D, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
                    rw [hInd]
            _ = ∫ ω in Dᶜ, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
                  exact (MeasureTheory.setIntegral_compl hDmeas hEventInt).symm
        · intro f hfd hfm hf
          have hfm' : ∀ n, MeasurableSet (f n) := fun n ↦ hmPast (f n) (hfm n)
          -- Proof comment: extend the identity from disjoint pieces to their countable union by
          -- summing both set integrals termwise.
          calc
            ∫ ω in ⋃ n, f n,
                (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ
                = ∑' n, ∫ ω in f n,
                    (μ⟦event | MeasurableSpace.comap (X s) ‹MeasurableSpace E›⟧) ω ∂μ := by
                      exact MeasureTheory.integral_iUnion hfm' hfd
                        (hCondInt.integrableOn.mono_set <|
                          Set.iUnion_subset fun _ ↦ Set.subset_univ _)
            _ = ∑' n, ∫ ω in f n, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
                  exact tsum_congr hf
            _ = ∫ ω in ⋃ n, f n, (event.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
                  symm
                  exact MeasureTheory.integral_iUnion hfm' hfd
                    (hEventInt.integrableOn.mono_set <|
                      Set.iUnion_subset fun _ ↦ Set.subset_univ _)
      · exact (stronglyMeasurable_condExp.mono hmPresentPast).aestronglyMeasurable


/-- For a countable state space with measurable singletons, the natural Markov property is
equivalent to equality of future singleton conditional probabilities given a positive-probability
finite history and given its terminal state. The observation times form a strict chain, expressed
by `StrictMono times` and the strict inequality from the last observation to the future time. -/
theorem hasNaturalMarkovProperty_iff_hasFiniteHistoryMarkovProperty
    [Countable E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : T → Ω → E) :
    HasNaturalMarkovProperty μ X ↔ HasFiniteHistoryMarkovProperty μ X := by
  -- Combine the two implications between the natural and finite-history properties.
  constructor
  · exact hasFiniteHistoryMarkovProperty_of_hasNaturalMarkovProperty μ X
  · exact hasNaturalMarkovProperty_of_hasFiniteHistoryMarkovProperty μ X

end ProbabilityTheory

end
