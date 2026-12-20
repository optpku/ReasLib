/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Independence.InfinitePi
public import ReasLib.Probability.Independence.SymmetricDifference
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import ReasLib.Probability.PMF.Uniform
import Mathlib.Probability.BorelCantelli
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Fair dice

Uniform product laws model two, three, and infinitely many fair die rolls.
For two rolls, odd sum is independent of the event that the first roll is
at most three. For three rolls, the three pairwise equality events are
pairwise independent but fail joint independence. The module also computes
a one-roll conditional probability and compares the Borel–Cantelli
behavior of independent sixes with repeated use of the same six event.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 2 and 8.
-/

@[expose] public section

open Set MeasureTheory

namespace ProbabilityTheory.FairDice

/-- The six outcomes of a single fair die, modeled by `Fin 6`. -/
abbrev Die := Fin 6

/-- The sample space of two successive die rolls. -/
abbrev TwoRolls := Die × Die

/-- The uniform law of a single fair die roll. -/
noncomputable abbrev dieMeasure : Measure Die :=
  (PMF.uniformOnFintype Die).toMeasure

/-- The law of two independent fair die rolls. -/
noncomputable abbrev twoRollMeasure : Measure TwoRolls :=
  dieMeasure.prod dieMeasure

/-- The event that the sum of the two rolls is odd. With the `Fin 6` encoding of die faces by
`0, 1, ..., 5`, this is equivalent to oddness of the face sum after adding `1` to each
coordinate. -/
def oddSumEvent : Set TwoRolls :=
  {ω | Odd ((ω.1 : ℕ) + (ω.2 : ℕ))}

/-- The event that the first roll is at most three. In the `Fin 6` encoding this is the condition
`ω.1 < 3`, corresponding to the faces `{1, 2, 3}`. -/
def firstRollAtMostThreeEvent : Set TwoRolls :=
  {ω | (ω.1 : ℕ) < 3}

/-- For two independent fair die rolls, an event depending only on the first roll is independent
of an event depending only on the second roll. -/
theorem indepSet_fst_snd (A B : Set Die) :
    IndepSet (Prod.fst ⁻¹' A) (Prod.snd ⁻¹' B) twoRollMeasure := by
  -- The two coordinate projections are independent under the product law.
  have hprod : (fun ω : TwoRolls ↦ ω.1) ⟂ᵢ[twoRollMeasure] (fun ω ↦ ω.2) := by
    simpa [twoRollMeasure] using
      (ProbabilityTheory.indepFun_prod (μ := dieMeasure) (ν := dieMeasure)
        (X := fun x : Die ↦ x) (Y := fun y : Die ↦ y) measurable_id measurable_id)
  -- Specialize independence of the coordinate maps to the chosen cylinder events.
  rw [ProbabilityTheory.indepFun_iff_indepSet_preimage measurable_fst measurable_snd] at hprod
  simpa using hprod A B (by simp) (by simp)

/-- For two independent fair die rolls, the event that the sum is odd is independent of the event
that the first roll is at most three. -/
theorem oddSum_indep_firstRollAtMostThree :
    IndepSet oddSumEvent firstRollAtMostThreeEvent twoRollMeasure := by
  let oddFaces : Set Die := {i | Odd (i : ℕ)}
  let evenFaces : Set Die := {i | Even (i : ℕ)}
  let smallFaces : Set Die := {i | (i : ℕ) < 3}
  have hcompl : oddFacesᶜ = evenFaces := by
    ext i
    exact Nat.not_odd_iff_even
  have hodd : oddSumEvent = (oddFaces ×ˢ oddFacesᶜ) ∪ (oddFacesᶜ ×ˢ oddFaces) := by
    ext ω
    rw [hcompl]
    simp only [oddSumEvent, oddFaces, evenFaces, mem_ofPred_eq, Set.mem_union, Set.mem_prod]
    rw [Nat.odd_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
    tauto
  have hoddCard : Fintype.card oddFaces = 3 := by
    change Fintype.card {i : Die // Odd (i : ℕ)} = 3
    rw [Fintype.card_subtype (fun i : Die ↦ Odd (i : ℕ))]
    decide
  have hevenCard : Fintype.card evenFaces = 3 := by
    change Fintype.card {i : Die // Even (i : ℕ)} = 3
    rw [Fintype.card_subtype (fun i : Die ↦ Even (i : ℕ))]
    decide
  have hbalance : dieMeasure oddFaces = dieMeasure oddFacesᶜ := by
    rw [hcompl, PMF.toMeasure_uniformOnFintype_apply oddFaces (by simp),
      PMF.toMeasure_uniformOnFintype_apply evenFaces (by simp), hoddCard, hevenCard]
  rw [hodd]
  change IndepSet _ (Prod.fst ⁻¹' smallFaces) (dieMeasure.prod dieMeasure)
  exact indepSet_xor_prod_fst_preimage oddFaces smallFaces oddFaces
    (by simp) (by simp) (by simp) hbalance

open scoped ENNReal BigOperators

/-- The sample space of three successive die rolls. -/
abbrev ThreeRolls := Fin 3 → Die

/-- The law of three independent fair die rolls. -/
noncomputable abbrev threeRollMeasure : Measure ThreeRolls :=
  Measure.pi fun _ : Fin 3 ↦ dieMeasure

/-- The three coordinate projections on the product space of die rolls are independent. -/
theorem iIndepFun_threeRolls_eval :
    iIndepFun Function.eval threeRollMeasure := by
  simpa [Function.eval, threeRollMeasure] using
    (iIndepFun_pi (fun _ : Fin 3 ↦ measurable_id.aemeasurable) :
      iIndepFun (fun i (ω : ThreeRolls) ↦ ω i) (Measure.pi fun _ : Fin 3 ↦ dieMeasure))

/-- The three diagonal events `ω₀ = ω₁`, `ω₁ = ω₂`, and `ω₀ = ω₂`. -/
def diagonalEqualityEvents : Fin 3 → Set ThreeRolls
  | 0 => {ω : ThreeRolls | ω 0 = ω 1}
  | 1 => {ω : ThreeRolls | ω 1 = ω 2}
  | 2 => {ω : ThreeRolls | ω 0 = ω 2}

/-- The event that all three rolls coincide. -/
def allEqualEvent : Set ThreeRolls :=
  {ω : ThreeRolls | ω 0 = ω 1 ∧ ω 1 = ω 2}

/-- The cylinder event that the `i`th roll equals the value `a`. -/
def rollEq (i : Fin 3) (a : Die) : Set ThreeRolls :=
  Function.eval i ⁻¹' {a}

/-- Two coordinates agree exactly when they lie in a common singleton
cylinder. -/
private lemma exists_rollEq_pair_iff {i j : Fin 3} (ω : ThreeRolls) :
    (∃ a : Die, ω ∈ rollEq i a ∧ ω ∈ rollEq j a) ↔ ω i = ω j := by
  constructor
  · rintro ⟨a, hi, hj⟩
    have hi' : ω i = a := by
      simpa [rollEq] using hi
    have hj' : ω j = a := by
      simpa [rollEq] using hj
    exact hi'.trans hj'.symm
  · intro hij
    refine ⟨ω i, ?_⟩
    constructor
    · simp [rollEq]
    · change ω j = ω i
      exact hij.symm

/-- All three coordinates agree exactly when they lie in a common
singleton cylinder. -/
private lemma exists_rollEq_triple_iff (ω : ThreeRolls) :
    (∃ a : Die, ω ∈ rollEq 0 a ∧ ω ∈ rollEq 1 a ∧ ω ∈ rollEq 2 a) ↔
      (ω 0 = ω 1 ∧ ω 1 = ω 2) := by
  constructor
  · rintro ⟨a, h0, h1, h2⟩
    have h0' : ω 0 = a := by
      simpa [rollEq] using h0
    have h1' : ω 1 = a := by
      simpa [rollEq] using h1
    have h2' : ω 2 = a := by
      simpa [rollEq] using h2
    exact ⟨h0'.trans h1'.symm, h1'.trans h2'.symm⟩
  · rintro ⟨h01, h12⟩
    refine ⟨ω 0, ?_, ?_, ?_⟩
    · simp [rollEq]
    · change ω 1 = ω 0
      exact h01.symm
    · change ω 2 = ω 0
      exact (h01.trans h12).symm

/-- `(6 : ℝ≥0∞)⁻¹ ^ 2 = (36 : ℝ≥0∞)⁻¹`. -/
private lemma invSixSq_eq_invThirtySix :
    ((6 : ℝ≥0∞)⁻¹) ^ 2 = (36 : ℝ≥0∞)⁻¹ := by
  -- Rewrite the square as a product and then collapse the product of inverses.
  have h36 : (36 : ℝ≥0∞) = 6 * 6 := by
    norm_num
  simp [pow_two, h36, ENNReal.mul_inv]

/-- `(36 : ℝ≥0∞)⁻¹ * (6 : ℝ≥0∞)⁻¹ = (216 : ℝ≥0∞)⁻¹`. -/
private lemma invThirtySix_mul_invSix_eq_invTwoHundredSixteen :
    (36 : ℝ≥0∞)⁻¹ * (6 : ℝ≥0∞)⁻¹ = (216 : ℝ≥0∞)⁻¹ := by
  -- Collapse the product of inverses to the inverse of the product `36 * 6 = 216`.
  have h216 : (216 : ℝ≥0∞) = 36 * 6 := by
    norm_num
  simp [h216, ENNReal.mul_inv]

/-- `(6 : ℝ≥0∞)⁻¹ ^ 3 = (216 : ℝ≥0∞)⁻¹`. -/
private lemma invSixCube_eq_invTwoHundredSixteen :
    ((6 : ℝ≥0∞)⁻¹) ^ 3 = (216 : ℝ≥0∞)⁻¹ := by
  rw [pow_succ, invSixSq_eq_invThirtySix]
  simpa [mul_comm] using invThirtySix_mul_invSix_eq_invTwoHundredSixteen

/-- `6 * (36 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹`. -/
private lemma six_mul_invThirtySix_eq_invSix :
    (6 : ℝ≥0∞) * (36 : ℝ≥0∞)⁻¹ = (6 : ℝ≥0∞)⁻¹ := by
  -- Rewrite `36⁻¹` as `(6 * 6)⁻¹` and cancel the leading factor `6`.
  have h36 : (36 : ℝ≥0∞) = 6 * 6 := by
    norm_num
  rw [h36]
  simpa [ENNReal.mul_inv] using
    ENNReal.mul_inv_cancel_left (a := (6 : ℝ≥0∞)) (b := (6 : ℝ≥0∞)⁻¹)
      (by norm_num) (by simp)

/-- `6 * (216 : ℝ≥0∞)⁻¹ = (36 : ℝ≥0∞)⁻¹`. -/
private lemma six_mul_invTwoHundredSixteen_eq_invThirtySix :
    (6 : ℝ≥0∞) * (216 : ℝ≥0∞)⁻¹ = (36 : ℝ≥0∞)⁻¹ := by
  -- Rewrite `216⁻¹` as `(6 * 36)⁻¹` and cancel the leading factor `6`.
  have h216 : (216 : ℝ≥0∞) = 6 * 36 := by
    norm_num
  rw [h216]
  simpa [ENNReal.mul_inv] using
    ENNReal.mul_inv_cancel_left (a := (6 : ℝ≥0∞)) (b := (36 : ℝ≥0∞)⁻¹)
      (by norm_num) (by simp)

/-- Intersecting all singleton cylinders equals the explicit threefold
intersection. -/
private lemma iInter_rollEq_eq_threefoldInter (a : Die) :
    (⋂ i, rollEq i a) = rollEq 0 a ∩ rollEq 1 a ∩ rollEq 2 a := by
  -- Identify the indexed intersection by checking membership coordinate-by-coordinate.
  ext ω
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact ⟨Set.mem_iInter.mp h 0, Set.mem_iInter.mp h 1⟩
    · exact Set.mem_iInter.mp h 2
  · intro h
    refine Set.mem_iInter.mpr ?_
    intro i
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2

-- Proof sketch: `threeRollMeasure` is a product measure, so the coordinate maps are independent;
-- apply this to the measurable sets `S i`.
/-- Events depending separately on the first, second, and third die roll are independent. -/
theorem iIndepSet_threeRolls_preimage (S : Fin 3 → Set Die) :
    iIndepSet (fun i ↦ Function.eval i ⁻¹' S i) threeRollMeasure := by
  refine (iIndepSet_iff_meas_biInter fun i ↦
    (measurable_pi_apply i) ((Set.toFinite (S i)).measurableSet)).2 ?_
  intro s
  exact iIndepFun_threeRolls_eval.measure_inter_preimage_eq_mul s
    (fun i _ ↦ (Set.toFinite (S i)).measurableSet)

/-- Each diagonal equality event is measurable. -/
lemma measurableSet_diagonalEqualityEvents (i : Fin 3) :
    MeasurableSet (diagonalEqualityEvents i) := by
  -- `ThreeRolls` is finite, so every subset is measurable.
  exact (Set.toFinite (diagonalEqualityEvents i)).measurableSet

/-- Each coordinate takes a fixed die value with probability `1 / 6`. -/
lemma threeRollMeasure_rollEq (i : Fin 3) (a : Die) :
    threeRollMeasure (rollEq i a) = (6 : ℝ≥0∞)⁻¹ := by
  -- Push the cylinder event along the evaluation map and use the uniform die law.
  have hEval : MeasurePreserving (Function.eval i) threeRollMeasure dieMeasure := by
    simpa [threeRollMeasure] using
      (measurePreserving_eval (μ := fun _ : Fin 3 ↦ dieMeasure) i)
  calc
    threeRollMeasure (rollEq i a) = dieMeasure {a} := by
          rw [← hEval.map_eq]
          simpa [rollEq] using
            (Measure.map_apply hEval.measurable (measurableSet_singleton a)).symm
    _ = (6 : ℝ≥0∞)⁻¹ := by
      rw [dieMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
      simp

/-- Fixing two distinct coordinates to the same die value has probability
`1 / 36`. -/
lemma threeRollMeasure_rollEq_inter {i j : Fin 3} (hij : i ≠ j) (a : Die) :
    threeRollMeasure (rollEq i a ∩ rollEq j a) = (36 : ℝ≥0∞)⁻¹ := by
  -- Apply the product formula to the two singleton cylinders.
  have hIndep : iIndepSet (fun k : Fin 3 ↦ rollEq k a) threeRollMeasure := by
    simpa [rollEq] using iIndepSet_threeRolls_preimage (fun _ : Fin 3 ↦ ({a} : Set Die))
  have hMeasure :
      threeRollMeasure (rollEq i a ∩ rollEq j a) =
        ((6 : ℝ≥0∞)⁻¹) ^ 2 := by
    simpa [hij, threeRollMeasure_rollEq] using
      hIndep.meas_biInter ({i, j} : Finset (Fin 3))
  calc
    threeRollMeasure (rollEq i a ∩ rollEq j a) = ((6 : ℝ≥0∞)⁻¹) ^ 2 := hMeasure
    _ = (36 : ℝ≥0∞)⁻¹ := invSixSq_eq_invThirtySix

/-- Fixing all three coordinates to the same die value has probability
`1 / 216`. -/
lemma threeRollMeasure_rollEq_inter_three (a : Die) :
    threeRollMeasure (rollEq 0 a ∩ rollEq 1 a ∩ rollEq 2 a) = (216 : ℝ≥0∞)⁻¹ := by
  -- Use independence of all three coordinate singleton cylinders.
  have hIndep : iIndepSet (fun k : Fin 3 ↦ rollEq k a) threeRollMeasure := by
    simpa [rollEq] using iIndepSet_threeRolls_preimage (fun _ : Fin 3 ↦ ({a} : Set Die))
  have hMeasure :
      threeRollMeasure (rollEq 0 a ∩ rollEq 1 a ∩ rollEq 2 a) =
        ((6 : ℝ≥0∞)⁻¹) ^ 3 := by
    rw [← iInter_rollEq_eq_threefoldInter a]
    simpa [threeRollMeasure_rollEq] using
      hIndep.meas_biInter (Finset.univ : Finset (Fin 3))
  calc
    threeRollMeasure (rollEq 0 a ∩ rollEq 1 a ∩ rollEq 2 a) = ((6 : ℝ≥0∞)⁻¹) ^ 3 := hMeasure
    _ = (216 : ℝ≥0∞)⁻¹ := invSixCube_eq_invTwoHundredSixteen

/-- Any pair of distinct diagonal events cuts out the all-equal event. -/
lemma diagonalEqualityEvents_inter_eq_allEqual {i j : Fin 3} (hij : i ≠ j) :
    diagonalEqualityEvents i ∩ diagonalEqualityEvents j = allEqualEvent := by
  -- There are only three diagonal events, so a case split identifies each pairwise intersection.
  fin_cases i <;> fin_cases j
  · contradiction
  · ext ω
    simp [diagonalEqualityEvents, allEqualEvent]
  · ext ω
    constructor
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.1, h.1.symm.trans h.2⟩
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.1, h.1.trans h.2⟩
  · ext ω
    constructor
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.2, h.1⟩
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.2, h.1⟩
  · contradiction
  · ext ω
    constructor
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.2.trans h.1.symm, h.1⟩
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.2, h.1.trans h.2⟩
  · ext ω
    constructor
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.2, h.2.symm.trans h.1⟩
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.1.trans h.2, h.1⟩
  · ext ω
    constructor
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.1.trans h.2.symm, h.2⟩
    · intro h
      simp [diagonalEqualityEvents, allEqualEvent] at h ⊢
      exact ⟨h.1.trans h.2, h.2⟩
  · contradiction

/-- The common intersection of the three diagonal events is the all-equal
event. -/
lemma iInter_diagonalEqualityEvents_eq_allEqual :
    (⋂ i, diagonalEqualityEvents i) = allEqualEvent := by
  -- The third diagonal equality follows from the first two.
  ext ω
  constructor
  · intro h
    have h0 : ω ∈ diagonalEqualityEvents (0 : Fin 3) := by
      exact Set.mem_iInter.mp h (0 : Fin 3)
    have h1 : ω ∈ diagonalEqualityEvents (1 : Fin 3) := by
      exact Set.mem_iInter.mp h (1 : Fin 3)
    have h01 : ω 0 = ω 1 := by
      simpa [diagonalEqualityEvents] using h0
    have h12 : ω 1 = ω 2 := by
      simpa [diagonalEqualityEvents] using h1
    simpa [allEqualEvent] using And.intro h01 h12
  · intro h
    have hEq : ω 0 = ω 1 ∧ ω 1 = ω 2 := by
      simpa [allEqualEvent] using h
    refine Set.mem_iInter.mpr ?_
    intro i
    fin_cases i
    · simpa [diagonalEqualityEvents] using hEq.1
    · simpa [diagonalEqualityEvents] using hEq.2
    · simpa [diagonalEqualityEvents] using hEq.1.trans hEq.2

/-- Each diagonal equality event has probability `1 / 6`. -/
lemma threeRollMeasure_diagonalEqualityEvent (i : Fin 3) :
    threeRollMeasure (diagonalEqualityEvents i) = (6 : ℝ≥0∞)⁻¹ := by
  fin_cases i
  ·
    -- Rewrite `ω 0 = ω 1` as a disjoint union over the common face value.
    have hUnion :
        diagonalEqualityEvents 0 =
          ⋃ a ∈ (Finset.univ : Finset Die),
            rollEq 0 a ∩ rollEq 1 a := by
      ext ω
      simpa [diagonalEqualityEvents] using (exists_rollEq_pair_iff (i := 0) (j := 1) ω).symm
    have hDisjoint : PairwiseDisjoint (↑(Finset.univ : Finset Die)) fun a ↦
        rollEq 0 a ∩ rollEq 1 a := by
      intro a ha b hb hab
      refine Set.disjoint_left.2 ?_
      intro ω hωa hωb
      have h0a : ω 0 = a := by
        simpa [rollEq] using hωa.1
      have h0b : ω 0 = b := by
        simpa [rollEq] using hωb.1
      exact hab (h0a.symm.trans h0b)
    calc
      threeRollMeasure (diagonalEqualityEvents 0) =
          ∑ a ∈ (Finset.univ : Finset Die),
            threeRollMeasure (rollEq 0 a ∩ rollEq 1 a) := by
        rw [hUnion, measure_biUnion_finset hDisjoint]
        intro a ha
        exact ((measurable_pi_apply 0) (measurableSet_singleton a)).inter
          ((measurable_pi_apply 1) (measurableSet_singleton a))
      _ = ∑ a ∈ (Finset.univ : Finset Die), (36 : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [threeRollMeasure_rollEq_inter (by decide : (0 : Fin 3) ≠ 1) a]
      _ = (6 : ℝ≥0∞)⁻¹ := by
        simpa using six_mul_invThirtySix_eq_invSix
  ·
    -- Rewrite `ω 1 = ω 2` as a disjoint union over the common face value.
    have hUnion :
        diagonalEqualityEvents 1 =
          ⋃ a ∈ (Finset.univ : Finset Die),
            rollEq 1 a ∩ rollEq 2 a := by
      ext ω
      simpa [diagonalEqualityEvents] using (exists_rollEq_pair_iff (i := 1) (j := 2) ω).symm
    have hDisjoint : PairwiseDisjoint (↑(Finset.univ : Finset Die)) fun a ↦
        rollEq 1 a ∩ rollEq 2 a := by
      intro a ha b hb hab
      refine Set.disjoint_left.2 ?_
      intro ω hωa hωb
      have h1a : ω 1 = a := by
        simpa [rollEq] using hωa.1
      have h1b : ω 1 = b := by
        simpa [rollEq] using hωb.1
      exact hab (h1a.symm.trans h1b)
    calc
      threeRollMeasure (diagonalEqualityEvents 1) =
          ∑ a ∈ (Finset.univ : Finset Die),
            threeRollMeasure (rollEq 1 a ∩ rollEq 2 a) := by
        rw [hUnion, measure_biUnion_finset hDisjoint]
        intro a ha
        exact ((measurable_pi_apply 1) (measurableSet_singleton a)).inter
          ((measurable_pi_apply 2) (measurableSet_singleton a))
      _ = ∑ a ∈ (Finset.univ : Finset Die), (36 : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [threeRollMeasure_rollEq_inter (by decide : (1 : Fin 3) ≠ 2) a]
      _ = (6 : ℝ≥0∞)⁻¹ := by
        simpa using six_mul_invThirtySix_eq_invSix
  ·
    -- Rewrite `ω 0 = ω 2` as a disjoint union over the common face value.
    have hUnion :
        diagonalEqualityEvents 2 =
          ⋃ a ∈ (Finset.univ : Finset Die),
            rollEq 0 a ∩ rollEq 2 a := by
      ext ω
      simpa [diagonalEqualityEvents] using (exists_rollEq_pair_iff (i := 0) (j := 2) ω).symm
    have hDisjoint : PairwiseDisjoint (↑(Finset.univ : Finset Die)) fun a ↦
        rollEq 0 a ∩ rollEq 2 a := by
      intro a ha b hb hab
      refine Set.disjoint_left.2 ?_
      intro ω hωa hωb
      have h0a : ω 0 = a := by
        simpa [rollEq] using hωa.1
      have h0b : ω 0 = b := by
        simpa [rollEq] using hωb.1
      exact hab (h0a.symm.trans h0b)
    calc
      threeRollMeasure (diagonalEqualityEvents 2) =
          ∑ a ∈ (Finset.univ : Finset Die),
            threeRollMeasure (rollEq 0 a ∩ rollEq 2 a) := by
        rw [hUnion, measure_biUnion_finset hDisjoint]
        intro a ha
        exact ((measurable_pi_apply 0) (measurableSet_singleton a)).inter
          ((measurable_pi_apply 2) (measurableSet_singleton a))
      _ = ∑ a ∈ (Finset.univ : Finset Die), (36 : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [threeRollMeasure_rollEq_inter (by decide : (0 : Fin 3) ≠ 2) a]
      _ = (6 : ℝ≥0∞)⁻¹ := by
        simpa using six_mul_invThirtySix_eq_invSix

/-- The all-equal event has probability `1 / 36`. -/
lemma threeRollMeasure_allEqualEvent :
    threeRollMeasure allEqualEvent = (36 : ℝ≥0∞)⁻¹ := by
  -- Rewrite the all-equal event as a disjoint union over the common face value.
  have hUnion :
      allEqualEvent =
        ⋃ a ∈ (Finset.univ : Finset Die),
          rollEq 0 a ∩ rollEq 1 a ∩ rollEq 2 a := by
    ext ω
    simpa [allEqualEvent, and_assoc] using (exists_rollEq_triple_iff ω).symm
  have hDisjoint : PairwiseDisjoint (↑(Finset.univ : Finset Die)) fun a ↦
      rollEq 0 a ∩ rollEq 1 a ∩ rollEq 2 a := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 ?_
    intro ω hωa hωb
    have h0a : ω 0 = a := by
      simpa [rollEq] using hωa.1.1
    have h0b : ω 0 = b := by
      simpa [rollEq] using hωb.1.1
    exact hab (h0a.symm.trans h0b)
  calc
    threeRollMeasure allEqualEvent =
        ∑ a ∈ (Finset.univ : Finset Die),
          threeRollMeasure (rollEq 0 a ∩ rollEq 1 a ∩ rollEq 2 a) := by
      rw [hUnion, measure_biUnion_finset hDisjoint]
      intro a ha
      exact (((measurable_pi_apply 0) (measurableSet_singleton a)).inter
        ((measurable_pi_apply 1) (measurableSet_singleton a))).inter
          ((measurable_pi_apply 2) (measurableSet_singleton a))
    _ = ∑ a ∈ (Finset.univ : Finset Die), (216 : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [threeRollMeasure_rollEq_inter_three a]
    _ = (36 : ℝ≥0∞)⁻¹ := by
      simpa using six_mul_invTwoHundredSixteen_eq_invThirtySix

-- Proof sketch: compute the probabilities of the pairwise intersections by counting outcomes in
-- the `216`-point sample space.
/-- The three diagonal equality events are pairwise independent. -/
theorem diagonalEqualityEvents_pairwise_indepSet :
    Pairwise fun i j ↦ IndepSet (diagonalEqualityEvents i) (diagonalEqualityEvents j)
      threeRollMeasure := by
  intro i j hij
  -- Rewrite independence as the product formula for the intersection measure.
  refine (indepSet_iff_measure_inter_eq_mul (measurableSet_diagonalEqualityEvents i)
    (measurableSet_diagonalEqualityEvents j) threeRollMeasure).2 ?_
  calc
    threeRollMeasure (diagonalEqualityEvents i ∩ diagonalEqualityEvents j) =
        threeRollMeasure allEqualEvent := by
          rw [diagonalEqualityEvents_inter_eq_allEqual hij]
    _ = (36 : ℝ≥0∞)⁻¹ := threeRollMeasure_allEqualEvent
    _ = (6 : ℝ≥0∞)⁻¹ * (6 : ℝ≥0∞)⁻¹ := by
      symm
      simpa [pow_two] using invSixSq_eq_invThirtySix
    _ = threeRollMeasure (diagonalEqualityEvents i) *
        threeRollMeasure (diagonalEqualityEvents j) := by
          rw [threeRollMeasure_diagonalEqualityEvent i, threeRollMeasure_diagonalEqualityEvent j]

-- Proof sketch: all three diagonal equalities hold exactly when all three rolls coincide, so the
-- probability of the triple intersection is `1 / 36`, whereas the product of the three marginal
-- probabilities is `1 / 216`.
/-- The three diagonal equality events are not independent as a family. -/
theorem not_iIndepSet_diagonalEqualityEvents :
    ¬ iIndepSet diagonalEqualityEvents threeRollMeasure := by
  intro hIndep
  -- Compare the triple intersection probability with the product of the marginals.
  have hMeasure :
      threeRollMeasure allEqualEvent =
        ∏ i ∈ (Finset.univ : Finset (Fin 3)),
          threeRollMeasure (diagonalEqualityEvents i) := by
    simpa [iInter_diagonalEqualityEvents_eq_allEqual] using
      hIndep.meas_biInter (Finset.univ : Finset (Fin 3))
  have hContradiction : (36 : ℝ≥0∞)⁻¹ = (216 : ℝ≥0∞)⁻¹ := by
    calc
      (36 : ℝ≥0∞)⁻¹ = threeRollMeasure allEqualEvent := by
        symm
        exact threeRollMeasure_allEqualEvent
      _ = ∏ i ∈ (Finset.univ : Finset (Fin 3)),
          threeRollMeasure (diagonalEqualityEvents i) := hMeasure
      _ = (216 : ℝ≥0∞)⁻¹ := by
        have hProd :
            (∏ i ∈ (Finset.univ : Finset (Fin 3)),
              threeRollMeasure (diagonalEqualityEvents i)) = ((6 : ℝ≥0∞)⁻¹) ^ 3 := by
          simp [threeRollMeasure_diagonalEqualityEvent]
        rw [hProd]
        exact invSixCube_eq_invTwoHundredSixteen
  norm_num at hContradiction

-- Proof sketch: for the first clause, use that `threeRollMeasure` is the uniform product measure
-- on `Fin 3 → Fin 6`, so events depending on disjoint coordinates are independent. For the second
-- clause, compute the probabilities of the three diagonal events and of their intersections by
-- counting outcomes.
/-- For three fair die rolls, events depending separately on the first, second, and
third coordinate are independent, while the events `ω₁ = ω₂`, `ω₂ = ω₃`, and `ω₁ = ω₃` are
pairwise independent but not independent as a triple. -/
theorem threeRolls_independence :
    (∀ S : Fin 3 → Set Die,
      iIndepSet (fun i ↦ Function.eval i ⁻¹' S i) threeRollMeasure) ∧
    Pairwise (fun i j ↦ IndepSet (diagonalEqualityEvents i) (diagonalEqualityEvents j)
      threeRollMeasure) ∧
    ¬ iIndepSet diagonalEqualityEvents threeRollMeasure := by
  exact ⟨iIndepSet_threeRolls_preimage, diagonalEqualityEvents_pairwise_indepSet,
    not_iIndepSet_diagonalEqualityEvents⟩

open scoped ProbabilityTheory

private theorem ennreal_inv_three_six_mul_two_six :
    ((3 : ℝ≥0∞) / 6)⁻¹ * ((2 : ℝ≥0∞) / 6) = (2 : ℝ≥0∞) / 3 := by
  rw [show ((3 : ℝ≥0∞) / 6) = (((3 : NNReal) / 6 : NNReal) : ℝ≥0∞) by simp]
  rw [show ((2 : ℝ≥0∞) / 6) = (((2 : NNReal) / 6 : NNReal) : ℝ≥0∞) by simp]
  rw [show (((((3 : NNReal) / 6 : NNReal) : ℝ≥0∞))⁻¹) =
      ((((3 : NNReal) / 6 : NNReal)⁻¹ : NNReal) : ℝ≥0∞) by
      simpa using (ENNReal.coe_inv (by norm_num : ((3 : NNReal) / 6 : NNReal) ≠ 0)).symm]
  rw [show ((2 : ℝ≥0∞) / 3) = (((2 : NNReal) / 3 : NNReal) : ℝ≥0∞) by simp]
  exact_mod_cast
    (show (((3 : NNReal) / 6 : NNReal)⁻¹) * ((2 : NNReal) / 6 : NNReal) = (2 : NNReal) / 3 by
      apply NNReal.coe_inj.mp
      norm_num)

-- Proof sketch: rewrite the conditioned event with `ProbabilityTheory.cond_apply`, compute the
-- two relevant uniform probabilities with `ProbabilityTheory.uniformOn_apply_finset`, and finish
-- with the finite-cardinality ratio `((3/6)⁻¹ * (2/6) = 2/3)`.
/-- For the uniform probability measure on the die faces `{1, \dots, 6}`, the
conditional probability that the outcome is odd, given that it is at most `3`, is `2/3`. -/
theorem uniformOn_cond_odd_given_le_three :
    (uniformOn (Set.Icc (1 : ℕ) 6))[({1, 3, 5} : Finset ℕ) | ({1, 2, 3} : Finset ℕ)] =
      (2 : ℝ≥0∞) / 3 := by
  simpa [Finset.coe_Icc] using
    (show (uniformOn (((Finset.Icc 1 6 : Finset ℕ) : Set ℕ)))[({1, 3, 5} : Finset ℕ) |
        ({1, 2, 3} : Finset ℕ)] = (2 : ℝ≥0∞) / 3 from by
      rw [cond_apply (show MeasurableSet ((({1, 2, 3} : Finset ℕ) : Set ℕ)) by simp)]
      rw [show ((({1, 2, 3} : Finset ℕ) : Set ℕ) ∩ (({1, 3, 5} : Finset ℕ) : Set ℕ)) =
          (({1, 3} : Finset ℕ) : Set ℕ) by
            ext n
            simp
            omega]
      rw [uniformOn_apply_finset, uniformOn_apply_finset]
      exact ennreal_inv_three_six_mul_two_six)

/-- A fair die assigns probability `1 / 6` to each face `a`. -/
theorem dieMeasure_singleton (a : Die) : dieMeasure {a} = (6 : ℝ≥0∞)⁻¹ := by
  rw [dieMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  simp

/-- The distinguished face encoding the outcome `6` inside `Fin 6`. -/
def sixFace : Die := 5

/-- The event that the `n`th die roll is a six. -/
def sixEvent (n : ℕ) : Set (ℕ → Die) :=
  Function.eval n ⁻¹' {sixFace}

/-- The product measure describing an infinite sequence of independent fair die rolls. -/
noncomputable abbrev infiniteRollMeasure : Measure (ℕ → Die) :=
  Measure.infinitePi (fun _ : ℕ ↦ dieMeasure)

/-- The fair die assigns probability `1 / 6` to the face corresponding to a six. -/
theorem dieMeasure_sixFace : dieMeasure {sixFace} = (6 : ℝ≥0∞)⁻¹ :=
  dieMeasure_singleton sixFace

/-- The constant family of events that a single fair die roll shows six. -/
def singleRollSixEvent : ℕ → Set Die := fun _ ↦ {sixFace}

/-- At each index, the event that the same roll shows six is the singleton containing
the six face. -/
@[simp]
theorem singleRollSixEvent_apply (n : ℕ) :
    singleRollSixEvent n = ({sixFace} : Set Die) := rfl

/-- The limsup of the repeated six event on one roll is the singleton containing the six face. -/
theorem limsup_singleRollSixEvent :
    Filter.limsup singleRollSixEvent Filter.atTop = ({sixFace} : Set Die) :=
  Filter.limsup_const (f := (Filter.atTop : Filter ℕ)) ({sixFace} : Set Die)

/-- The sum of the probabilities of the repeated six event on a single fair die roll diverges. -/
theorem tsum_measure_singleRollSixEvent_eq_top :
    (∑' n : ℕ, dieMeasure (singleRollSixEvent n)) = ∞ := by
  simp_rw [singleRollSixEvent_apply, dieMeasure_sixFace]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp [ENNReal.inv_eq_zero])

/-- The limsup of the repeated six event on a single fair die roll has probability `1 / 6`. -/
theorem measure_limsup_singleRollSixEvent :
    dieMeasure (Filter.limsup singleRollSixEvent Filter.atTop) = (6 : ℝ≥0∞)⁻¹ := by
  rw [limsup_singleRollSixEvent]
  exact dieMeasure_sixFace

/-- Repeating the six event on one fair die roll gives a divergent sum of probabilities and
a limsup probability of `1 / 6`, illustrating the role of independence in the second
Borel–Cantelli lemma. -/
theorem singleRollSixEvent_borelCantelliCounterexample :
    ((∑' n : ℕ, dieMeasure (singleRollSixEvent n)) = ∞) ∧
      dieMeasure (Filter.limsup singleRollSixEvent Filter.atTop) = (6 : ℝ≥0∞)⁻¹ :=
  ⟨tsum_measure_singleRollSixEvent_eq_top, measure_limsup_singleRollSixEvent⟩

/-- Each coordinate-six event is measurable in the product `σ`-algebra on infinite die-roll
sequences. -/
theorem measurableSet_sixEvent (n : ℕ) : MeasurableSet (sixEvent n) :=
  measurable_pi_apply n (measurableSet_singleton sixFace)

/-- The events that the `n`th roll is a six form an independent family under the fair-die product
measure. -/
theorem iIndepSet_sixEvent : iIndepSet sixEvent infiniteRollMeasure :=
  iIndepSet_eval_preimage_infinitePi_toMeasure (PMF.uniformOnFintype Die) (fun _ ↦ {sixFace})

/-- The sum of the probabilities of the coordinate-six events diverges. -/
theorem tsum_measure_sixEvent_eq_top :
    (∑' n : ℕ, infiniteRollMeasure (sixEvent n)) = ∞ := by
  have hconst (n : ℕ) : infiniteRollMeasure (sixEvent n) = (6 : ℝ≥0∞)⁻¹ := by
    calc
      infiniteRollMeasure (sixEvent n) = dieMeasure {sixFace} :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ dieMeasure) n).measure_preimage
          (measurableSet_singleton sixFace).nullMeasurableSet
      _ = (6 : ℝ≥0∞)⁻¹ := dieMeasure_sixFace
  simp_rw [hconst]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp [ENNReal.inv_eq_zero])

/-- For an infinite sequence of independent fair die rolls, the event that a six occurs infinitely
often has probability one. -/
theorem measure_limsup_sixEvent_eq_one :
    infiniteRollMeasure (Filter.limsup sixEvent Filter.atTop) = 1 :=
  ProbabilityTheory.measure_limsup_eq_one measurableSet_sixEvent iIndepSet_sixEvent
    tsum_measure_sixEvent_eq_top

end ProbabilityTheory.FairDice
