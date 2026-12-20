/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Kernel.Irreducible
public import ReasLib.Probability.Process.Markov.Recurrence
import ReasLib.Probability.Kernel.Singleton
import ReasLib.Probability.Process.Markov.Irreducibility
import ReasLib.Probability.Process.Markov.Restart

/-!
# Recurrence and communication of states

In a countable Markov chain, a state reachable with positive probability
at a positive time from a recurrent state is itself recurrent. The two
states hit each other at positive times almost surely. This also gives
almost-sure entrance into sets containing a reachable state. The module
proves recurrence of finite irreducible chains and supplies a transition
matrix formulation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

section CommunicationProofs

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E] [MeasurableSingletonClass E]
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}

private lemma existsMinimalPosTransitionMassOfEverHitsProbabilityPos
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] {x y : E}
    (hxy : 0 < (everHitsProbability P X) x y) :
    ∃ n : ℕ, 0 < n ∧ 0 < (κ n) x ({y} : Set E) ∧
      ∀ m : ℕ, 0 < m → m < n → (κ m) x ({y} : Set E) = 0 := by
  let S : Set ℕ := {n : ℕ | 0 < n ∧ 0 < (κ n) x ({y} : Set E)}
  have hS : S.Nonempty := by
    rcases _root_.ProbabilityTheory.existsPosStepMass_of_everHitsProbability_pos (P := P) (X := X) (κ := κ) hxy with
      ⟨n, hnpos, hmass⟩
    exact ⟨n, hnpos, hmass⟩
  let n : ℕ := Nat.find hS
  have hn_mem : n ∈ S := Nat.find_spec hS
  refine ⟨n, hn_mem.1, hn_mem.2, ?_⟩
  intro m hmpos hmn
  by_contra hmass_ne_zero
  have hmass : 0 < (κ m) x ({y} : Set E) := by
    exact bot_lt_iff_ne_bot.mpr hmass_ne_zero
  have hnle : n ≤ m := Nat.find_min' hS ⟨hmpos, hmass⟩
  exact (not_le_of_gt hmn) hnle

private lemma measurableSet_stateEvent_generated
    (Y : ℕ → Ω → E) (y : E) {i n : ℕ} (hi : i ≤ n) :
    MeasurableSet[generatedFiltrationSpace Y n] {ω | Y i ω = y} := by
  have hYi : Measurable[generatedFiltrationSpace Y n] (Y i) :=
    Measurable.of_comap_le ((present_le_generatedFiltrationSpace Y i).trans
      (generatedFiltrationSpace_mono Y hi))
  simpa [Set.preimage] using hYi (MeasurableSet.singleton y)

private lemma measurableSet_firstReturnTimeTail_generated
    (x : E) (n : ℕ) :
    MeasurableSet[generatedFiltrationSpace X n]
      {ω | ((n : ℕ) : ℕ∞) < (iteratedEntranceTime X x 1) ω} := by
  have hEq :
      {ω | ((n : ℕ) : ℕ∞) < (iteratedEntranceTime X x 1) ω} =
        {ω | (iteratedEntranceTime X x 1) ω ≤ n}ᶜ := by
    ext ω
    simp
  rw [hEq]
  have hEqLe :
      {ω | (iteratedEntranceTime X x 1) ω ≤ n} =
        ⋃ j ∈ ((Finset.Icc 1 n : Finset ℕ) : Set ℕ), {ω | X j ω = x} := by
    ext ω
    simp [firstReturnTime_le_iff, Set.mem_Icc, and_assoc]
  rw [hEqLe]
  exact
    (MeasurableSet.biUnion (Set.to_countable _) fun j hj ↦
      measurableSet_stateEvent_generated (Y := X) x ((Finset.mem_Icc.mp hj).2)).compl

private lemma measure_stateEvent_eq_transitionMass
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (s y : E) (n : ℕ) :
    (P s : Measure Ω) {ω | X n ω = y} = (κ n) s ({y} : Set E) := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  have hpreimage : {ω | X n ω = y} = X n ⁻¹' ({y} : Set E) := by
    ext ω
    simp
  rw [hpreimage]
  rw [← Measure.map_apply (hReal.measurable_process n) (MeasurableSet.singleton y)]
  rw [hReal.transition_eq s n]

private lemma measurableSet_positiveFutureHitEvent
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) (n : ℕ) :
    MeasurableSet {ω | ∃ m : ℕ, 0 < m ∧ X (n + m) ω = x} := by
  have hEq :
      {ω | ∃ m : ℕ, 0 < m ∧ X (n + m) ω = x} =
        ⋃ m : ℕ, {ω | 0 < m ∧ X (n + m) ω = x} := by
    ext ω
    simp
  rw [hEq]
  refine MeasurableSet.iUnion fun m ↦ ?_
  by_cases hm : 0 < m
  · have hEqm : {ω | 0 < m ∧ X (n + m) ω = x} = {ω | X (n + m) ω = x} := by
      ext ω
      simp [hm]
    rw [hEqm]
    let hReal : IsMarkovProcessRealization κ P X := inferInstance
    simpa [Set.preimage] using (hReal.measurable_process (n + m)) (MeasurableSet.singleton x)
  · have hEqm : {ω | 0 < m ∧ X (n + m) ω = x} = (∅ : Set Ω) := by
      ext ω
      simp [hm]
    rw [hEqm]
    exact MeasurableSet.empty

private lemma firstReturnEscape_eq_compl_positiveFutureHitEvent
    (x : E) :
    {ω | (iteratedEntranceTime X x 1) ω = ⊤} = {ω | ∃ m : ℕ, 0 < m ∧ X m ω = x}ᶜ := by
  ext ω
  constructor
  · intro hω
    simp
    intro m hm hmx
    have hlt :
        MeasureTheory.hittingAfter X ({x} : Set E) 1 ω < ⊤ :=
      (hittingAfter_singleton_lt_top_iff X x ω).2 ⟨m, hm, hmx⟩
    exact ne_of_lt hlt (by simpa [iteratedEntranceTime_one] using! hω)
  · intro hω
    have hnot : ¬ ∃ m : ℕ, 0 < m ∧ X m ω = x := by
      simpa using hω
    by_contra htop
    have hlt :
        MeasureTheory.hittingAfter X ({x} : Set E) 1 ω < ⊤ := by
      simpa [iteratedEntranceTime_one] using! lt_top_iff_ne_top.2 htop
    rcases (hittingAfter_singleton_lt_top_iff X x ω).1 hlt with ⟨m, hm, hmx⟩
    exact hnot ⟨m, hm, hmx⟩

private lemma measure_inter_prefix_escapeEvent_eq_mul
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    {s x y : E} {A : Set Ω} {n : ℕ}
    (hA_meas : MeasurableSet[generatedFiltrationSpace X n] A)
    (hA_sub : A ⊆ {ω | X n ω = y})
    (hA_tail : A ⊆ {ω | (n : ℕ∞) < iteratedEntranceTime X x 1 ω}) :
    (P s : Measure Ω) (A ∩ {ω | iteratedEntranceTime X x 1 ω = ⊤}) =
      (P y : Measure Ω) {ω | iteratedEntranceTime X x 1 ω = ⊤} * (P s : Measure Ω) A := by
  let hit : Set Ω := {ω | ∃ m : ℕ, 0 < m ∧ X (n + m) ω = x}
  let hit₀ : Set Ω := {ω | ∃ m : ℕ, 0 < m ∧ X m ω = x}
  have hhit : MeasurableSet hit :=
    measurableSet_positiveFutureHitEvent (P := P) (X := X) (κ := κ) x n
  have hhit₀ : MeasurableSet hit₀ := by
    simpa only [hit₀, Nat.zero_add] using
      measurableSet_positiveFutureHitEvent (P := P) (X := X) (κ := κ) x 0
  have hA : MeasurableSet A :=
    (generatedFiltrationSpace_le_ambient X
      (IsMarkovProcessRealization.measurable_process (κ := κ) (P := P)) n) _ hA_meas
  have hescape : A ∩ {ω | iteratedEntranceTime X x 1 ω = ⊤} = A \ (A ∩ hit) := by
    rw [firstReturnEscape_eq_compl_positiveFutureHitEvent (X := X) x]
    ext ω
    constructor
    · rintro ⟨hωA, hω₀⟩
      refine ⟨hωA, ?_⟩
      rintro ⟨_, m, hm, hmx⟩
      exact hω₀ ⟨n + m, by omega, hmx⟩
    · rintro ⟨hωA, hω⟩
      refine ⟨hωA, ?_⟩
      rintro ⟨j, hj, hjx⟩
      have hnj : n < j := by
        by_contra! hjn
        exact (not_le_of_gt (hA_tail hωA))
          ((firstReturnTime_le_iff (X := X) x n ω).2 ⟨j, ⟨hj, hjn⟩, hjx⟩)
      exact hω ⟨hωA, j - n, Nat.sub_pos_of_lt hnj, by
        rwa [Nat.add_sub_of_le hnj.le]⟩
  have hfactor : (P s : Measure Ω) (A ∩ hit) =
      (P y : Measure Ω) hit₀ * (P s : Measure Ω) A := by
    simpa only [hit, hit₀, everHitsProbability_def, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      (measure_inter_futureHit_eq_mul (κ := κ) (x := s) (z := x) hA_meas hA_sub)
  rw [hescape, measure_sdiff Set.inter_subset_left (hA.inter hhit).nullMeasurableSet
      (measure_ne_top _ _), hfactor, firstReturnEscape_eq_compl_positiveFutureHitEvent,
    show {ω | ∃ m : ℕ, 0 < m ∧ X m ω = x} = hit₀ from rfl,
    prob_compl_eq_one_sub hhit₀,
    ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ _), one_mul]

private lemma measure_firstReturnEscape_eq_zero_of_isRecurrentState
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x : E) (hx : IsRecurrentState P X x) :
    (P x : Measure Ω) {ω | (iteratedEntranceTime X x 1) ω = ⊤} = 0 := by
  have hmeas :
      MeasurableSet {ω | (iteratedEntranceTime X x 1) ω = ⊤} := by
    rw [firstReturnEscape_eq_compl_positiveFutureHitEvent (X := X) x]
    exact (by simpa only [Nat.zero_add] using
      (measurableSet_positiveFutureHitEvent (P := P) (X := X) (κ := κ) x 0).compl)
  have hreal :
      (P x : Measure Ω).real {ω | (iteratedEntranceTime X x 1) ω = ⊤} = 0 := by
    have hcomp :
        {ω | (iteratedEntranceTime X x 1) ω = ⊤}ᶜ = {ω | ∃ m : ℕ, 0 < m ∧ X m ω = x} := by
      ext ω
      simp [firstReturnEscape_eq_compl_positiveFutureHitEvent (X := X) x]
    -- Proof comment: the escape event is the complement of the positive-time hit event, whose
    -- probability is `F(x, x) = 1` by recurrence.
    calc
      (P x : Measure Ω).real {ω | (iteratedEntranceTime X x 1) ω = ⊤}
          = (P x : Measure Ω).real ({ω | (iteratedEntranceTime X x 1) ω = ⊤}ᶜ)ᶜ := by simp
      _ = 1 - (P x : Measure Ω).real ({ω | (iteratedEntranceTime X x 1) ω = ⊤}ᶜ) := by
            simpa using
              (MeasureTheory.probReal_compl_eq_one_sub (μ := (P x : Measure Ω))
                (s := {ω | (iteratedEntranceTime X x 1) ω = ⊤}ᶜ) hmeas.compl)
      _ = 1 - (everHitsProbability P X) x x := by
            rw [hcomp]
            simp [everHitsProbability_def]
      _ = 0 := by
            simp [IsRecurrentState] at hx
            simp [hx]
  simpa [MeasureTheory.Measure.real_def, ENNReal.toReal_eq_zero_iff] using hreal

private lemma measure_minimalCommunicationPrefix_eq_stateEvent
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    {x y : E} {n : ℕ}
    (hxy_ne : x ≠ y)
    (hnpos : 0 < n)
    (hmin : ∀ m : ℕ, 0 < m → m < n → (κ m) x ({y} : Set E) = 0) :
    (P x : Measure Ω) {ω | X n ω = y ∧ ((n : ℕ) : ℕ∞) < (iteratedEntranceTime X x 1) ω} =
      (P x : Measure Ω) {ω | X n ω = y} := by
  let A : Set Ω := {ω | X n ω = y ∧ ((n : ℕ) : ℕ∞) < (iteratedEntranceTime X x 1) ω}
  let bad : Set Ω := {ω | X n ω = y} \ A
  have hbad_zero : (P x : Measure Ω) bad = 0 := by
    have hbad_subset :
        bad ⊆ ⋃ m ∈ ((Finset.Icc 1 (n - 1) : Finset ℕ) : Set ℕ),
          ({ω | X m ω = x} ∩ {ω | X n ω = y}) := by
      intro ω hω
      have hτle : (iteratedEntranceTime X x 1) ω ≤ n := by
        by_contra hτgt
        exact hω.2 ⟨hω.1, lt_of_not_ge hτgt⟩
      rcases (firstReturnTime_le_iff (X := X) x n ω).1 hτle with
        ⟨m, ⟨hm1, hmn⟩, hmx⟩
      have hmn' : m ≤ n - 1 := by
        have hm_ne : m ≠ n := by
          intro hm_eq
          exact hxy_ne (hmx.symm.trans (by simpa [hm_eq] using hω.1))
        exact Nat.le_pred_of_lt (lt_of_le_of_ne hmn hm_ne)
      exact Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2
        ⟨Finset.mem_Icc.mpr ⟨hm1, hmn'⟩, ⟨hmx, hω.1⟩⟩⟩
    have hzero_each :
        ∀ m : ℕ,
          m ∈ ((Finset.Icc 1 (n - 1) : Finset ℕ) : Set ℕ) →
            (P x : Measure Ω) ({ω | X m ω = x} ∩ {ω | X n ω = y}) = 0 := by
      intro m hm
      have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hmn : m < n := by
        exact lt_of_le_of_lt (Finset.mem_Icc.mp hm).2
          (Nat.sub_lt (Nat.succ_le_of_lt hnpos) zero_lt_one)
      have hgap_zero : (κ (n - m)) x ({y} : Set E) = 0 := by
        have hgap_pos : 0 < n - m := Nat.sub_pos_of_lt hmn
        have hgap_lt : n - m < n := Nat.sub_lt (Nat.succ_le_of_lt hnpos) hmpos
        exact hmin (n - m) hgap_pos hgap_lt
      have hmeas : MeasurableSet[generatedFiltrationSpace X m] {ω | X m ω = x} := by
        simpa using measurableSet_stateEvent_generated (Y := X) x le_rfl
      have hsub : {ω | X m ω = x} ⊆ {ω | X m ω = x} := by
        intro ω hω
        exact hω
      have hstep :
          (P x : Measure Ω) ({ω | X m ω = x} ∩ {ω | X (m + (n - m)) ω = y}) =
            (κ (n - m)) x ({y} : Set E) * (P x : Measure Ω) {ω | X m ω = x} := by
        exact measure_inter_futureState_eq_mul
          (P := P) (X := X) (κ := κ) (x := x) (y := x) (z := y)
          (A := {ω | X m ω = x}) (n := m) (m := n - m) hmeas hsub
      simpa [Nat.add_sub_of_le hmn.le, hgap_zero] using hstep
    have hbad_zero_union :
        (P x : Measure Ω)
          (⋃ m ∈ ((Finset.Icc 1 (n - 1) : Finset ℕ) : Set ℕ),
            ({ω | X m ω = x} ∩ {ω | X n ω = y})) = 0 := by
      exact measure_iUnion_null fun m ↦
        measure_iUnion_null fun hm ↦ hzero_each m hm
    have hbad_le :
        (P x : Measure Ω) bad ≤
          (P x : Measure Ω)
            (⋃ m ∈ ((Finset.Icc 1 (n - 1) : Finset ℕ) : Set ℕ),
              ({ω | X m ω = x} ∩ {ω | X n ω = y})) :=
      MeasureTheory.measure_mono hbad_subset
    exact le_antisymm (le_trans hbad_le (le_of_eq hbad_zero_union)) bot_le
  have hA_subset : A ⊆ {ω | X n ω = y} := by
    intro ω hω
    exact hω.1
  apply le_antisymm
  · exact MeasureTheory.measure_mono hA_subset
  · have hcover : {ω | X n ω = y} ⊆ A ∪ bad := by
      intro ω hω
      by_cases hωA : ω ∈ A
      · exact Or.inl hωA
      · exact Or.inr ⟨hω, hωA⟩
    calc
      (P x : Measure Ω) {ω | X n ω = y}
          ≤ (P x : Measure Ω) (A ∪ bad) := MeasureTheory.measure_mono hcover
      _ ≤ (P x : Measure Ω) A + (P x : Measure Ω) bad := MeasureTheory.measure_union_le _ _
      _ = (P x : Measure Ω) A := by simp [hbad_zero]

private lemma reverseEverHitsProbability_eq_one_of_recurrent_of_pos
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] {x y : E}
    (hxy_ne : x ≠ y) (hx : IsRecurrentState P X x) (hxy : 0 < (everHitsProbability P X) x y) :
    (everHitsProbability P X) y x = 1 := by
  rcases existsMinimalPosTransitionMassOfEverHitsProbabilityPos
      (P := P) (X := X) (κ := κ) hxy with ⟨n, hnpos, hmass, hmin⟩
  let A : Set Ω := {ω | X n ω = y ∧ ((n : ℕ) : ℕ∞) < (iteratedEntranceTime X x 1) ω}
  let escape : Set Ω := {ω | (iteratedEntranceTime X x 1) ω = ⊤}
  have hA_meas : MeasurableSet[generatedFiltrationSpace X n] A := by
    exact
      (measurableSet_stateEvent_generated (Y := X) y (hi := le_rfl)).inter
        (measurableSet_firstReturnTimeTail_generated (X := X) x n)
  have hA_sub : A ⊆ {ω | X n ω = y} := by
    intro ω hω
    exact hω.1
  have hA_tail : A ⊆ {ω | ((n : ℕ) : ℕ∞) < (iteratedEntranceTime X x 1) ω} := by
    intro ω hω
    exact hω.2
  have hA_eq :
      (P x : Measure Ω) A = (P x : Measure Ω) {ω | X n ω = y} :=
    measure_minimalCommunicationPrefix_eq_stateEvent
      (P := P) (X := X) (κ := κ) hxy_ne hnpos hmin
  have hA_pos : 0 < (P x : Measure Ω) A := by
    rw [hA_eq, measure_stateEvent_eq_transitionMass (P := P) (X := X) (κ := κ) x y n]
    exact hmass
  have hfactor :
      (P x : Measure Ω) (A ∩ escape) = (P y : Measure Ω) escape * (P x : Measure Ω) A :=
    measure_inter_prefix_escapeEvent_eq_mul
      (P := P) (X := X) (κ := κ) (s := x) (x := x) (y := y) (A := A) (n := n)
      hA_meas hA_sub hA_tail
  have hleft_zero : (P x : Measure Ω) (A ∩ escape) = 0 := by
    apply le_antisymm
    · exact le_trans (MeasureTheory.measure_mono Set.inter_subset_right)
        (le_of_eq (measure_firstReturnEscape_eq_zero_of_isRecurrentState
          (P := P) (X := X) (κ := κ) x hx))
    · exact bot_le
  have hEscape_zero : (P y : Measure Ω) escape = 0 := by
    have hmul_zero : (P y : Measure Ω) escape * (P x : Measure Ω) A = 0 := by
      simpa [hleft_zero] using hfactor.symm
    rcases mul_eq_zero.mp hmul_zero with hzero | hzero
    · exact hzero
    · exact (hA_pos.ne' hzero).elim
  have hescape_meas : MeasurableSet escape := by
    change MeasurableSet {ω | iteratedEntranceTime X x 1 ω = ⊤}
    rw [firstReturnEscape_eq_compl_positiveFutureHitEvent (X := X) x]
    simpa only [Nat.zero_add] using
      (measurableSet_positiveFutureHitEvent (P := P) (X := X) (κ := κ) x 0).compl
  -- Proof comment: zero escape probability from `y` means the positive-time hit event of `x`
  -- has probability one under `P y`.
  calc
    (everHitsProbability P X) y x = (P y : Measure Ω).real {ω | ∃ m : ℕ, 0 < m ∧ X m ω = x} := by
      simp [everHitsProbability_def]
    _ = (P y : Measure Ω).real (escapeᶜ) := by
          simpa [escape, firstReturnEscape_eq_compl_positiveFutureHitEvent (X := X) x]
    _ = 1 - (P y : Measure Ω).real escape := by
          simpa using
            (MeasureTheory.probReal_compl_eq_one_sub (μ := (P y : Measure Ω))
              (s := escape) hescape_meas)
    _ = 1 := by simp [MeasureTheory.Measure.real_def, hEscape_zero]

private lemma singletonStepMass_mul_singletonStepMass_le_stepMass
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (a b c : E) (m n : ℕ) :
    (κ m) a ({b} : Set E) * (κ n) b ({c} : Set E) ≤ (κ (m + n)) a ({c} : Set E) := by
  rw [← (inferInstance : IsMarkovProcessRealization κ P X).semigroup.comp_eq m n]
  exact mul_singletonMass_le_compSingletonMass (κ m) (κ n) a b c

private lemma greenFunctionTop_of_greenFunctionSelfTop_andStepMass
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x y : E) {k : ℕ}
    (hxx_top : (greenFunction P X) x x = ⊤)
    (hstep : 0 < (κ k) y ({x} : Set E)) :
    (greenFunction P X) y x = ⊤ := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let hX : IsStochasticProcess X := fun n ↦ hReal.measurable_process n
  let c : ℝ≥0∞ := (κ k) y ({x} : Set E)
  have hc_ne_zero : c ≠ 0 := hstep.ne'
  have hxx_series :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = x} = ⊤ := by
    simpa [greenFunction_eq_tsum_stateProbabilities P X hX x x] using hxx_top
  have hterm_le :
      ∀ n : ℕ,
        (P x : Measure Ω) {ω | X n ω = x} * c ≤
          (P y : Measure Ω) {ω | X (k + n) ω = x} := by
    intro n
    -- Proof comment: a positive `k`-step path from `y` to `x` followed by an `n`-step return at
    -- `x` gives a lower bound on the `(k + n)`-step mass from `y` back to `x`.
    calc
      (P x : Measure Ω) {ω | X n ω = x} * c
        = ((κ n) x ({x} : Set E)) * c := by
            rw [measure_stateEvent_eq_transitionMass (κ := κ) x x n]
      _ = ((κ n) x ({x} : Set E)) * ((κ k) y ({x} : Set E)) := by
            simp [c]
      _ = ((κ k) y ({x} : Set E)) * ((κ n) x ({x} : Set E)) := by
            rw [mul_comm]
      _ ≤ ((κ (k + n)) y) ({x} : Set E) := by
            simpa [add_comm] using
              singletonStepMass_mul_singletonStepMass_le_stepMass
                (P := P) (X := X) (κ := κ) y x x k n
      _ = (P y : Measure Ω) {ω | X (k + n) ω = x} := by
            rw [measure_stateEvent_eq_transitionMass (κ := κ) y x (k + n)]
  have hscaled_top :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = x} * c = ⊤ := by
    calc
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = x} * c
        = (∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = x}) * c := by
            rw [ENNReal.tsum_mul_right]
      _ = ⊤ := by
            simpa [hxx_series, hc_ne_zero] using
              congrArg (fun t : ℝ≥0∞ ↦ t * c) hxx_series
  have htail_top :
      ∑' n : ℕ, (P y : Measure Ω) {ω | X (k + n) ω = x} = ⊤ := by
    apply top_unique
    rw [← hscaled_top]
    exact ENNReal.tsum_le_tsum hterm_le
  have htail_le :
      ∑' n : ℕ, (P y : Measure Ω) {ω | X (k + n) ω = x} ≤
        ∑' n : ℕ, (P y : Measure Ω) {ω | X n ω = x} := by
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ ↦ k + n)
      (by
        intro a b hab
        exact Nat.add_left_cancel hab)
      (fun n : ℕ ↦ (P y : Measure Ω) {ω | X n ω = x})
  have hyx_series_top :
      ∑' n : ℕ, (P y : Measure Ω) {ω | X n ω = x} = ⊤ := by
    apply top_unique
    rw [← htail_top]
    exact htail_le
  simpa [greenFunction_eq_tsum_stateProbabilities P X hX y x] using hyx_series_top

private lemma greenFunctionSelf_eq_top_of_greenFunctionTop_andStepMass
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    (x y : E) {k : ℕ}
    (hxy_top : (greenFunction P X) x y = ⊤)
    (hkx : 0 < (κ k) y ({x} : Set E)) :
    (greenFunction P X) x x = ⊤ := by
  let hReal : IsMarkovProcessRealization κ P X := inferInstance
  let hX : IsStochasticProcess X := fun n ↦ hReal.measurable_process n
  let c : ℝ≥0∞ := (κ k) y ({x} : Set E)
  have hc_ne_zero : c ≠ 0 := hkx.ne'
  have hy_series :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = y} = ⊤ := by
    simpa [greenFunction_eq_tsum_stateProbabilities P X hX x y] using hxy_top
  have hterm_le :
      ∀ n : ℕ,
        (P x : Measure Ω) {ω | X n ω = y} * c ≤
          (P x : Measure Ω) {ω | X (n + k) ω = x} := by
    intro n
    -- Proof comment: the cross mass at time `n` followed by the positive `k`-step path from `y`
    -- back to `x` yields a lower bound on the diagonal mass at time `n + k`.
    calc
      (P x : Measure Ω) {ω | X n ω = y} * c
        = ((κ n) x ({y} : Set E)) * c := by
            rw [measure_stateEvent_eq_transitionMass (κ := κ) x y n]
      _ = ((κ n) x ({y} : Set E)) * ((κ k) y ({x} : Set E)) := by
            simp [c]
      _ ≤ ((κ (n + k)) x) ({x} : Set E) := by
            simpa using
              singletonStepMass_mul_singletonStepMass_le_stepMass
                (P := P) (X := X) (κ := κ) x y x n k
      _ = (P x : Measure Ω) {ω | X (n + k) ω = x} := by
            rw [measure_stateEvent_eq_transitionMass (κ := κ) x x (n + k)]
  have hscaled_top :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = y} * c = ⊤ := by
    calc
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = y} * c
        = (∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = y}) * c := by
            rw [ENNReal.tsum_mul_right]
      _ = ⊤ := by
            simpa [hy_series, hc_ne_zero] using
              congrArg (fun t : ℝ≥0∞ ↦ t * c) hy_series
  have htail_top :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X (n + k) ω = x} = ⊤ := by
    apply top_unique
    rw [← hscaled_top]
    exact ENNReal.tsum_le_tsum hterm_le
  by_contra hxx_ne_top
  have hdiag_series_ne_top :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = x} ≠ ⊤ := by
    simpa [greenFunction_eq_tsum_stateProbabilities P X hX x x] using hxx_ne_top
  have hdiag_lt_top :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = x} < ⊤ :=
    lt_top_iff_ne_top.2 hdiag_series_ne_top
  have htail_le :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X (n + k) ω = x} ≤
        ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = x} := by
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ ↦ n + k)
      (by
        intro a b hab
        exact Nat.add_right_cancel hab)
      (fun n : ℕ ↦ (P x : Measure Ω) {ω | X n ω = x})
  have htail_ne_top :
      ∑' n : ℕ, (P x : Measure Ω) {ω | X (n + k) ω = x} ≠ ⊤ := by
    exact lt_top_iff_ne_top.1 (lt_of_le_of_lt htail_le hdiag_lt_top)
  exact htail_ne_top htail_top

private lemma greenFunctionSelf_eq_top_of_recurrent_and_twoWayStepMass
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X]
    {x y : E} {k l : ℕ}
    (hx : IsRecurrentState P X x)
    (hkxy : 0 < (κ k) x ({y} : Set E))
    (hlyx : 0 < (κ l) y ({x} : Set E)) :
    (greenFunction P X) y y = ⊤ := by
  have hgreen_xx : (greenFunction P X) x x = ⊤ :=
    greenFunctionSelf_eq_top_of_isRecurrentState (P := P) (X := X) (κ := κ) x hx
  -- Proof comment: first pull infinite diagonal mass at `x` back to the cross term `G(y, x)`,
  -- then use the positive `x -> y` step to close the diagonal at `y`.
  have hgreen_yx : (greenFunction P X) y x = ⊤ :=
    greenFunctionTop_of_greenFunctionSelfTop_andStepMass
      (P := P) (X := X) (κ := κ) x y hgreen_xx hlyx
  exact
    greenFunctionSelf_eq_top_of_greenFunctionTop_andStepMass
      (P := P) (X := X) (κ := κ) y x hgreen_yx hkxy

private lemma offDiagonalCommunicationConclusion
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] {x y : E}
    (hxy_ne : x ≠ y) (hx : IsRecurrentState P X x) (hxy : 0 < (everHitsProbability P X) x y) :
    IsRecurrentState P X y ∧ (everHitsProbability P X) x y = 1 ∧ (everHitsProbability P X) y x = 1 := by
  have hyx : (everHitsProbability P X) y x = 1 :=
    reverseEverHitsProbability_eq_one_of_recurrent_of_pos
      (P := P) (X := X) (κ := κ) hxy_ne hx hxy
  have hyx_pos : 0 < (everHitsProbability P X) y x := by
    simpa [hyx]
  rcases _root_.ProbabilityTheory.existsPosStepMass_of_everHitsProbability_pos
      (P := P) (X := X) (κ := κ) hxy with ⟨k, hk, hkxy⟩
  rcases _root_.ProbabilityTheory.existsPosStepMass_of_everHitsProbability_pos
      (P := P) (X := X) (κ := κ) hyx_pos with ⟨l, hl, hlyx⟩
  have hgreen_yy : (greenFunction P X) y y = ⊤ :=
    greenFunctionSelf_eq_top_of_recurrent_and_twoWayStepMass
      (P := P) (X := X) (κ := κ) hx hkxy hlyx
  have hyrec : IsRecurrentState P X y :=
    isRecurrentState_of_greenFunctionSelf_eq_top (P := P) (X := X) (κ := κ) y hgreen_yy
  have hxy_one : (everHitsProbability P X) x y = 1 := by
    -- Proof comment: after recurrence has been transported to `y`, swap the roles of `x` and
    -- `y` in the reverse-hit lemma.
    exact
      reverseEverHitsProbability_eq_one_of_recurrent_of_pos
        (P := P) (X := X) (κ := κ) hxy_ne.symm hyrec hyx_pos
  exact ⟨hyrec, hxy_one, hyx⟩

end CommunicationProofs

section FiniteRecurrence

variable {E : Type u} {Ω : Type v} [MeasurableSpace Ω]

/-- If a finite Green row has infinite total mass, then some entry in that row is infinite. -/
private lemma exists_greenFunction_eq_top_of_rowSum_eq_top [fintype : Fintype E]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x : E)
    (hrow : ∑ y : E, greenFunction P X x y = ⊤) :
    ∃ y : E, greenFunction P X x y = ⊤ := by
  by_contra hnone
  have hlt : ∑ y : E, greenFunction P X x y < ⊤ := by
    refine ENNReal.sum_lt_top.2 ?_
    intro y _
    exact lt_top_iff_ne_top.2 fun hy ↦ hnone ⟨y, hy⟩
  exact hlt.ne hrow

variable [MeasurableSpace E] [MeasurableSingletonClass E]

/-- At a fixed time `n`, the state probabilities under `P x` sum to one over the finite
state space if the time-`n` coordinate of `X` is measurable. -/
private lemma stateProbabilitySum_eq_one [fintype : Fintype E]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (x : E) (n : ℕ) (hX : Measurable (X n)) :
    ∑ y : E, (P x : Measure Ω) {ω | X n ω = y} = 1 := by
  let μ : Measure E := (P x : Measure Ω).map (X n)
  calc
    ∑ y : E, (P x : Measure Ω) {ω | X n ω = y} = ∑ y : E, μ {y} := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact (Measure.map_apply hX (measurableSet_singleton y)).symm
    _ = ∑' y : E, μ {y} := by rw [tsum_fintype]
    _ = μ Set.univ := by
      rw [← μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ, Set.indicator_univ]
    _ = 1 := by
      dsimp [μ]
      rw [Measure.map_apply hX MeasurableSet.univ]
      simp

/-- Every Green row of a stochastic process has infinite total mass on a finite state space. -/
private lemma greenFunctionRowSum_eq_top [fintype : Fintype E]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (hX : IsStochasticProcess X) (x : E) :
    ∑ y : E, greenFunction P X x y = ⊤ := by
  calc
    ∑ y : E, greenFunction P X x y
      = ∑ y : E, ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = y} := by
          exact Finset.sum_congr rfl fun y _ ↦
            greenFunction_eq_tsum_stateProbabilities P X hX x y
    _ = ∑' y : E, ∑' n : ℕ, (P x : Measure Ω) {ω | X n ω = y} := by
          rw [tsum_fintype]
    _ = ∑' n : ℕ, ∑' y : E, (P x : Measure Ω) {ω | X n ω = y} := ENNReal.tsum_comm
    _ = ∑' n : ℕ, (1 : ℝ≥0∞) := by
          refine tsum_congr fun n ↦ ?_
          rw [tsum_fintype]
          exact stateProbabilitySum_eq_one P X x n (hX n)
    _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- A pathwise irreducible realization `X` of a kernel semigroup with starting laws `P`
on a finite state space with measurable singletons is recurrent at every state. -/
theorem isRecurrentMarkovChain_of_finite_irreducible [Finite E]
    {κ : ℕ → Kernel E E} (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [hReal : IsMarkovProcessRealization κ P X] (hirr : IsIrreducibleMarkovChain P X) :
    IsRecurrentMarkovChain P X := by
  classical
  intro x
  obtain ⟨y, hy_top⟩ :=
    exists_greenFunction_eq_top_of_rowSum_eq_top (fintype := Fintype.ofFinite E) P X x
      (greenFunctionRowSum_eq_top (fintype := Fintype.ofFinite E) P X
        hReal.measurable_process x)
  have hxx_top : greenFunction P X x x = ⊤ := by
    by_cases hyx : y = x
    · simpa [hyx] using hy_top
    · have hyx_green : 0 < greenFunctionFrom P X 1 y x :=
        (isIrreducibleMarkovChain_iff_greenFunctionFrom_one_pos_offDiagonal
          (κ := κ) P X).1 hirr hyx
      obtain ⟨k, _, hkx⟩ :=
        existsPosStepMass_of_greenFunctionFrom_one_pos (κ := κ) P X hyx_green
      exact greenFunctionSelf_eq_top_of_greenFunctionTop_andStepMass
        (P := P) (X := X) (κ := κ) x y hy_top hkx
  exact isRecurrentState_of_greenFunctionSelf_eq_top (κ := κ) x hxx_top

end FiniteRecurrence

section FiniteMatrixRecurrence

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω] [Finite E]

/-- A pathwise irreducible process `X` with starting laws `P` realizing the powers of the kernel
of a matrix `p` on a finite discrete measurable state space is recurrent at every state. -/
theorem isRecurrentMarkovChain_of_finite_matrix_irreducible
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n) P X]
    (hirr : IsIrreducibleMarkovChain P X) : IsRecurrentMarkovChain P X :=
  isRecurrentMarkovChain_of_finite_irreducible (κ := fun n ↦ discreteMatrixKernel p ^ n) P X hirr

/-- A process `X` with starting laws `P` realizing the powers of the kernel of a matrix `p` on a
finite discrete measurable state space is recurrent at every state if the kernel is irreducible
with respect to counting measure. -/
theorem isRecurrentMarkovChain_of_finite_count_irreducible
    (p : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n) P X]
    [hirr : Kernel.IsIrreducible (Measure.count : Measure E) (discreteMatrixKernel p)] :
    IsRecurrentMarkovChain P X :=
  isRecurrentMarkovChain_of_finite_matrix_irreducible p P X
    (IsMarkovProcessRealization.isIrreducibleMarkovChain (P := P) (X := X) hirr)

end FiniteMatrixRecurrence

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E] [MeasurableSingletonClass E] [hcount : Countable E]
variable {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
include hcount

/-- If a recurrent state `x` has positive probability of a strictly positive-time visit to
`y`, then `y` is recurrent. -/
theorem IsRecurrentState.of_hit_pos
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] {x y : E}
    (hx : IsRecurrentState P X x) (hxy : 0 < (everHitsProbability P X) x y) :
    IsRecurrentState P X y := by
  by_cases hxy_eq : x = y
  · -- Proof comment: on the diagonal the conclusion is exactly the hypothesis `hx`.
    subst hxy_eq
    simpa using hx
  · -- Proof comment: the off-diagonal work is packaged into the local communication helper.
    exact (offDiagonalCommunicationConclusion (P := P) (X := X) (κ := κ) hxy_eq hx hxy).1

/-- If a recurrent state `x` has positive probability of a strictly positive-time visit to
`y`, then the chain started at `x` hits `y` at a strictly positive time almost surely. -/
theorem IsRecurrentState.hit_prob_eq_one
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] {x y : E}
    (hx : IsRecurrentState P X x) (hxy : 0 < (everHitsProbability P X) x y) :
    (everHitsProbability P X) x y = 1 := by
  by_cases hxy_eq : x = y
  · -- Proof comment: on the diagonal recurrence is exactly the identity `(everHitsProbability P X) x x = 1`.
    subst hxy_eq
    simpa [IsRecurrentState] using hx
  · -- Proof comment: the off-diagonal almost-sure hit statement is part of the packaged helper.
    exact (offDiagonalCommunicationConclusion (P := P) (X := X) (κ := κ) hxy_eq hx hxy).2.1

/-- From a recurrent state `x`, the entrance into any set `A` containing a state
`y` with positive probability of a positive-time visit occurs almost surely at positive time. -/
theorem IsRecurrentState.hittingAfter_one_prob_eq_one
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] {x y : E} {A : Set E}
    (hx : IsRecurrentState P X x) (hxy : 0 < everHitsProbability P X x y) (hy : y ∈ A) :
    (P x : Measure Ω) {ω | hittingAfter X A 1 ω < ⊤} = 1 := by
  have hhit := hx.hit_prob_eq_one (κ := κ) hxy
  rw [everHitsProbability_def, Measure.real_def, ENNReal.toReal_eq_one_iff] at hhit
  refine le_antisymm prob_le_one ?_
  rw [← hhit]
  apply measure_mono
  rintro ω ⟨n, hn, hXn⟩
  have hmem : X n ω ∈ A := by rwa [hXn]
  exact lt_of_le_of_lt (hittingAfter_le_of_mem (i := n) hn hmem) (by simp)

/-- If a recurrent state `x` has positive probability of a strictly positive-time visit to
`y`, then the chain started at `y` hits `x` at a strictly positive time almost surely. -/
theorem IsRecurrentState.reverse_hit_prob_eq_one
    {κ : ℕ → Kernel E E} [IsMarkovProcessRealization κ P X] {x y : E}
    (hx : IsRecurrentState P X x) (hxy : 0 < (everHitsProbability P X) x y) :
    (everHitsProbability P X) y x = 1 := by
  by_cases hxy_eq : x = y
  · -- Proof comment: on the diagonal this is again the recurrence identity for `x`.
    subst hxy_eq
    simpa [IsRecurrentState] using hx
  · -- Proof comment: the reverse almost-sure hit statement is the key off-diagonal conclusion.
    exact (offDiagonalCommunicationConclusion (P := P) (X := X) (κ := κ) hxy_eq hx hxy).2.2

end ProbabilityTheory
