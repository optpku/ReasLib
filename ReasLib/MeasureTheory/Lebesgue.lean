/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import ReasLib.MeasureTheory.Measure.NullSets

/-!
# Lebesgue measure on Euclidean space

The Lebesgue measure on finite-dimensional Euclidean space, its defining axioms, and the
existence theorem constructing the canonical measure together with its measurable sets.
For real Lebesgue measure, Carathéodory measurability implies null measurability, and
there exists a subset of the unit interval that is not null measurable.
-/

namespace MeasureTheory.Lebesgue

/-- The Lebesgue measure axioms for a family `M` of subsets of `Fin n → ℝ` and a function
`m : Set (Fin n → ℝ) → ENNReal`. The family `M` contains every open set and is closed under
complements, countable unions, and countable intersections; `m ∅` is `0` and every value lies
between `0` and `⊤`; `m` is countably additive on pairwise disjoint measurable families;
the unit cube `Set.Icc 0 1` has measure `1`; and translations preserve measurability and
measure. -/
public def IsLebesgueMeasureAxioms (n : ℕ)
    (M : Set (Set (Fin n → ℝ))) (m : Set (Fin n → ℝ) → ENNReal) : Prop :=
  (∀ Ω : Set (Fin n → ℝ), IsOpen Ω → Ω ∈ M) ∧
    (∀ Ω : Set (Fin n → ℝ), Ω ∈ M → Ωᶜ ∈ M) ∧
      (∀ Ω : ℕ → Set (Fin n → ℝ), (∀ j : ℕ, Ω j ∈ M) → (⋃ j : ℕ, Ω j) ∈ M) ∧
        (∀ Ω : ℕ → Set (Fin n → ℝ), (∀ j : ℕ, Ω j ∈ M) → (⋂ j : ℕ, Ω j) ∈ M) ∧
          (m ∅ = 0) ∧
            (∀ Ω : Set (Fin n → ℝ), Ω ∈ M → 0 ≤ m Ω ∧ m Ω ≤ ⊤) ∧
              (∀ A : ℕ → Set (Fin n → ℝ),
                (∀ j : ℕ, A j ∈ M) →
                  Pairwise (fun i j : ℕ => Disjoint (A i) (A j)) →
                    m (⋃ j : ℕ, A j) = ∑' j : ℕ, m (A j)) ∧
                (m (Set.Icc (0 : Fin n → ℝ) 1) = 1) ∧
                  (∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
                    Ω ∈ M →
                      (fun y : Fin n → ℝ => x + y) '' Ω ∈ M ∧
                        m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω)

/-- For every finite dimension `n`, there exist a family of measurable subsets of
`Fin n → ℝ` and an `ENNReal`-valued set function satisfying the Lebesgue measure axioms. -/
public theorem exists_lebesgue_measure_axioms (n : ℕ) :
    ∃ (M : Set (Set (Fin n → ℝ))) (m : Set (Fin n → ℝ) → ENNReal),
      IsLebesgueMeasureAxioms n M m := by
  refine ⟨{ Ω : Set (Fin n → ℝ) | MeasurableSet Ω }, MeasureTheory.volume, ?_⟩
  constructor
  · intro Ω hΩ
    exact hΩ.measurableSet
  constructor
  · intro Ω hΩ
    simpa using (show MeasurableSet Ω from hΩ).compl
  constructor
  · intro Ω hΩ
    have hΩ' : ∀ j : ℕ, MeasurableSet (Ω j) := by
      intro j
      simpa using (hΩ j)
    exact MeasurableSet.iUnion hΩ'
  constructor
  · intro Ω hΩ
    have hΩ' : ∀ j : ℕ, MeasurableSet (Ω j) := by
      intro j
      simpa using (hΩ j)
    exact MeasurableSet.iInter hΩ'
  constructor
  · simp
  constructor
  · intro Ω hΩ
    exact ⟨bot_le, le_top⟩
  constructor
  · intro A hA hpair
    simpa [Function.onFun] using
      (MeasureTheory.measure_iUnion (μ := MeasureTheory.volume) (f := A) hpair hA)
  constructor
  · simpa using
      (Real.volume_Icc_pi (a := (0 : Fin n → ℝ)) (b := (1 : Fin n → ℝ)))
  · intro Ω x hΩ
    refine ⟨?_, ?_⟩
    · simpa [Set.image_add_left] using
        (show MeasurableSet Ω from hΩ).preimage (measurable_const_add (-x))
    · simp [Set.image_add_left]

/-- For Lebesgue outer measure on `ℝ`, Carathéodory measurability implies null measurability
for the associated measure `volume`. -/
public lemma nullMeasurableSet_of_isCaratheodory
    {E : Set ℝ}
    (hE : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  let U : ℕ → Set ℝ := fun n =>
    MeasureTheory.toMeasurable (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (E ∩ Set.Icc (-(n : ℝ)) n)
  have hU_meas : ∀ n : ℕ, MeasurableSet (U n) := by
    intro n
    exact MeasureTheory.measurableSet_toMeasurable (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (E ∩ Set.Icc (-(n : ℝ)) n)
  have hU_diff_zero : ∀ n : ℕ,
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n \ E) = 0 := by
    intro n
    have hU_eq :
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) =
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (E ∩ Set.Icc (-(n : ℝ)) n) := by
      simp [U, MeasureTheory.measure_toMeasurable]
    have hInter_le :
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (E ∩ Set.Icc (-(n : ℝ)) n) ≤
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n ∩ E) := by
      apply MeasureTheory.measure_mono
      intro x hx
      exact ⟨MeasureTheory.subset_toMeasurable (MeasureTheory.volume : MeasureTheory.Measure ℝ)
        (E ∩ Set.Icc (-(n : ℝ)) n) hx, hx.1⟩
    have hUinter_le :
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n ∩ E) ≤
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) := by
      exact MeasureTheory.measure_mono Set.inter_subset_left
    have hUinter_ge :
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) ≤
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n ∩ E) := by
      calc
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) =
            (MeasureTheory.volume : MeasureTheory.Measure ℝ) (E ∩ Set.Icc (-(n : ℝ)) n) := hU_eq
        _ ≤ (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n ∩ E) := hInter_le
    have hUinter_eq :
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n ∩ E) =
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) := by
      exact le_antisymm hUinter_le hUinter_ge
    have hCarU :
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) =
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n ∩ E) +
            (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n \ E) :=
      hE (U n)
    have hUfinite : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) ≠ ⊤ := by
      rw [hU_eq]
      refine (lt_of_le_of_lt
        (MeasureTheory.measure_mono
          (Set.inter_subset_right : E ∩ Set.Icc (-(n : ℝ)) n ⊆ Set.Icc (-(n : ℝ)) n))
        ?_).ne
      simp [Real.volume_Icc]
    have hAdd :
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) + 0 =
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) +
            (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n \ E) := by
      simpa [hUinter_eq] using hCarU
    have hAdd' :
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) +
            (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n \ E) =
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n) + 0 :=
      hAdd.symm
    exact (ENNReal.add_right_inj hUfinite).1 hAdd'
  let V : Set ℝ := ⋃ n : ℕ, U n
  have hSubset : E ⊆ V := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    have hxIcc : x ∈ Set.Icc (-(n : ℝ)) n := by
      have habs : -(n : ℝ) ≤ x ∧ x ≤ (n : ℝ) := (abs_le).1 hn
      exact ⟨habs.1, habs.2⟩
    have hxU : x ∈ U n := by
      exact MeasureTheory.subset_toMeasurable (MeasureTheory.volume : MeasureTheory.Measure ℝ)
        (E ∩ Set.Icc (-(n : ℝ)) n) ⟨hx, hxIcc⟩
    exact Set.mem_iUnion.2 ⟨n, hxU⟩
  have hV_meas : MeasurableSet V := by
    exact MeasurableSet.iUnion hU_meas
  have hV_diff_zero : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (V \ E) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (V \ E) =
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ n : ℕ, U n \ E) := by
            simp [V, Set.iUnion_sdiff]
      _ ≤ ∑' n : ℕ, (MeasureTheory.volume : MeasureTheory.Measure ℝ) (U n \ E) :=
            MeasureTheory.measure_iUnion_le (fun n => U n \ E)
      _ = 0 := by simp [hU_diff_zero]
  have hAE : E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] V := by
    refine (MeasureTheory.ae_eq_set).2 ?_
    constructor
    · have hEmpty : E \ V = ∅ := Set.sdiff_eq_empty.2 hSubset
      simp [hEmpty]
    · exact hV_diff_zero
  exact ⟨V, hV_meas, hAE⟩

end MeasureTheory.Lebesgue

open scoped BigOperators

/-- Vitali-type bounded witness in `Set.Icc (0 : ℝ) 1`
that is not null measurable for Lebesgue measure. -/
public theorem exists_nonNullMeasurableSet_volume_Icc_real :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  let I : Type := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}
  let ratDiffSetoid : Setoid I :=
    { r := fun x y => ∃ q : ℚ, ((x : ℝ) - (y : ℝ)) = q
      iseqv := by
        refine ⟨?_, ?_, ?_⟩
        · intro x
          exact ⟨0, by norm_num⟩
        · intro x y hxy
          rcases hxy with ⟨q, hq⟩
          refine ⟨-q, ?_⟩
          calc
            ((y : ℝ) - (x : ℝ)) = -(((x : ℝ) - (y : ℝ))) := by ring
            _ = -((q : ℚ) : ℝ) := by simp [hq]
            _ = (((-q : ℚ)) : ℝ) := by norm_num
        · intro x y z hxy hyz
          rcases hxy with ⟨q1, hq1⟩
          rcases hyz with ⟨q2, hq2⟩
          refine ⟨q1 + q2, ?_⟩
          calc
            ((x : ℝ) - (z : ℝ)) = ((x : ℝ) - (y : ℝ)) + ((y : ℝ) - (z : ℝ)) := by ring
            _ = ((q1 : ℚ) : ℝ) + ((q2 : ℚ) : ℝ) := by simp [hq1, hq2]
            _ = (((q1 + q2 : ℚ)) : ℝ) := by norm_num }
  let mkQ : I → Quotient ratDiffSetoid := fun x => Quotient.mk'' x
  let chooseRep : Quotient ratDiffSetoid → I := fun c => Classical.choose (Quotient.exists_rep c)
  have chooseRep_spec : ∀ c : Quotient ratDiffSetoid, mkQ (chooseRep c) = c := by
    intro c
    exact Classical.choose_spec (Quotient.exists_rep c)
  let E : Set ℝ := Set.range fun c : Quotient ratDiffSetoid => ((chooseRep c : I) : ℝ)
  have E_subset_Icc : E ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases hx with ⟨c, rfl⟩
    exact (chooseRep c).property
  have E_diff_rat_eq :
      ∀ {x y : ℝ}, x ∈ E → y ∈ E → (∃ q : ℚ, x - y = q) → x = y := by
    intro x y hx hy hxy
    rcases hx with ⟨cx, rfl⟩
    rcases hy with ⟨cy, rfl⟩
    rcases hxy with ⟨q, hq⟩
    have hclass : mkQ (chooseRep cx) = mkQ (chooseRep cy) := by
      exact Quotient.sound ⟨q, hq⟩
    have hcx : mkQ (chooseRep cx) = cx := chooseRep_spec cx
    have hcy : mkQ (chooseRep cy) = cy := chooseRep_spec cy
    have hcxcy : cx = cy := by simpa [hcx, hcy] using hclass
    simp [hcxcy]
  let T : ℚ → Set ℝ := fun q => {x : ℝ | x - (q : ℝ) ∈ E}
  let Q0 : Type := {q : ℚ // (-1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (1 : ℝ)}
  have disjoint_T_of_ne : ∀ {q1 q2 : ℚ}, q1 ≠ q2 → Disjoint (T q1) (T q2) := by
    intro q1 q2 hneq
    refine Set.disjoint_left.2 ?_
    intro x hx1 hx2
    have hrat : ∃ q : ℚ, (x - (q1 : ℝ)) - (x - (q2 : ℝ)) = q := by
      refine ⟨q2 - q1, ?_⟩
      norm_num [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have hEq : (x - (q1 : ℝ)) = (x - (q2 : ℝ)) := E_diff_rat_eq hx1 hx2 hrat
    have : (q1 : ℝ) = (q2 : ℝ) := by linarith
    exact hneq (Rat.cast_inj.1 this)
  have cover_Icc_by_Q0 : Set.Icc (0 : ℝ) 1 ⊆ ⋃ q : Q0, T q.1 := by
    intro x hx
    let xI : I := ⟨x, hx⟩
    let c : Quotient ratDiffSetoid := mkQ xI
    let vI : I := chooseRep c
    have hvInE : (vI : ℝ) ∈ E := by
      refine ⟨c, rfl⟩
    have hclassEq : mkQ vI = mkQ xI := by
      simp [c, vI, chooseRep_spec]
    have hrel : ratDiffSetoid.r vI xI := Quotient.exact hclassEq
    rcases hrel with ⟨r, hr⟩
    have hr' : (vI : ℝ) - x = (r : ℝ) := by simpa [xI] using hr
    have hDiffEq : x - (vI : ℝ) = ((-r : ℚ) : ℝ) := by
      calc
        x - (vI : ℝ) = -((vI : ℝ) - x) := by ring
        _ = -((r : ℝ)) := by simp [hr']
        _ = ((-r : ℚ) : ℝ) := by norm_num
    have hqLower : (-1 : ℝ) ≤ ((-r : ℚ) : ℝ) := by
      have hDiffLower : (-1 : ℝ) ≤ x - (vI : ℝ) := by
        have hx0 : (0 : ℝ) ≤ x := hx.1
        have hv1 : (vI : ℝ) ≤ 1 := vI.property.2
        linarith
      simpa [hDiffEq] using hDiffLower
    have hqUpper : (((-r : ℚ) : ℝ)) ≤ (1 : ℝ) := by
      have hDiffUpper : x - (vI : ℝ) ≤ (1 : ℝ) := by
        have hx1 : x ≤ (1 : ℝ) := hx.2
        have hv0 : (0 : ℝ) ≤ (vI : ℝ) := vI.property.1
        linarith
      simpa [hDiffEq] using hDiffUpper
    refine Set.mem_iUnion.2 ⟨⟨-r, hqLower, hqUpper⟩, ?_⟩
    have hxplus : x + (r : ℝ) = (vI : ℝ) := by linarith [hr']
    have hxplusIn : x + (r : ℝ) ∈ E := by simpa [hxplus] using hvInE
    simpa [T, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hxplusIn
  have union_Q0_subset_Icc : (⋃ q : Q0, T q.1) ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨q, hxq⟩
    have hInE : x - (q.1 : ℝ) ∈ E := hxq
    have hInIcc : x - (q.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := E_subset_Icc hInE
    have hq0 : (-1 : ℝ) ≤ (q.1 : ℝ) := q.2.1
    have hq1 : (q.1 : ℝ) ≤ (1 : ℝ) := q.2.2
    constructor
    · have hx0 : (0 : ℝ) ≤ x - (q.1 : ℝ) := hInIcc.1
      linarith
    · have hx1 : x - (q.1 : ℝ) ≤ (1 : ℝ) := hInIcc.2
      linarith
  have hE_not_null :
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    intro hE_null
    have hT_null : ∀ q : ℚ,
        MeasureTheory.NullMeasurableSet (T q) (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
      intro q
      change MeasureTheory.NullMeasurableSet (((fun x : ℝ => x + (-(q : ℝ))) ⁻¹' E))
        (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      exact hE_null.preimage
        (MeasureTheory.quasiMeasurePreserving_add_right
          (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (g := (-(q : ℝ))))
    have hT_measure : ∀ q : ℚ,
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) (T q) =
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) E := by
      intro q
      change (MeasureTheory.volume : MeasureTheory.Measure ℝ) (((fun x : ℝ => x + (-(q : ℝ))) ⁻¹' E))
        = (MeasureTheory.volume : MeasureTheory.Measure ℝ) E
      exact MeasureTheory.measure_preimage_add_right
        (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (g := (-(q : ℝ))) (A := E)
    have hLowerQ0 :
        (1 : ENNReal) ≤
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ q : Q0, T q.1) := by
      calc
        (1 : ENNReal) = (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (0 : ℝ) 1) := by
          simp [Real.volume_Icc]
        _ ≤ (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ q : Q0, T q.1) :=
          MeasureTheory.measure_mono cover_Icc_by_Q0
    by_cases hZero : (MeasureTheory.volume : MeasureTheory.Measure ℝ) E = 0
    · have hPairwiseQ0 : Pairwise (fun q1 q2 : Q0 => Disjoint (T q1.1) (T q2.1)) := by
        intro q1 q2 hne
        exact disjoint_T_of_ne (fun hEq => hne (Subtype.ext hEq))
      have hPairwiseAeQ0 :
          Pairwise (fun q1 q2 : Q0 =>
            MeasureTheory.AEDisjoint (MeasureTheory.volume : MeasureTheory.Measure ℝ)
              (T q1.1) (T q2.1)) := by
        intro q1 q2 hne
        exact (hPairwiseQ0 hne).aedisjoint
      have hU0 :
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ q : Q0, T q.1) = 0 := by
        calc
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ q : Q0, T q.1)
              = ∑' q : Q0, (MeasureTheory.volume : MeasureTheory.Measure ℝ) (T q.1) :=
                  MeasureTheory.measure_iUnion₀ hPairwiseAeQ0 (fun q => hT_null q.1)
          _ = 0 := by simp [hT_measure, hZero]
      have hImpossible : ¬ ((1 : ENNReal) ≤ 0) := by simp
      have hLowerQ0' := hLowerQ0
      rw [hU0] at hLowerQ0'
      exact hImpossible hLowerQ0'
    · let qSeq : ℕ → Q0 := fun n => by
        refine ⟨(1 : ℚ) / (n + 2), ?_⟩
        constructor
        · have hnonnegQ : (0 : ℚ) ≤ (1 : ℚ) / (n + 2) := by positivity
          have hnonnegR : (0 : ℝ) ≤ (((1 : ℚ) / (n + 2) : ℚ) : ℝ) := by exact_mod_cast hnonnegQ
          linarith
        · have hpos : (0 : ℚ) < (n + 2 : ℚ) := by positivity
          have hden_ge_one_nat : (1 : ℕ) ≤ n + 2 := by omega
          have hden_ge_one_q : (1 : ℚ) ≤ (n + 2 : ℚ) := by exact_mod_cast hden_ge_one_nat
          have hleQ : (1 : ℚ) / (n + 2) ≤ 1 := by
            exact (div_le_iff₀ hpos).2 (by simpa using hden_ge_one_q)
          exact_mod_cast hleQ
      have qSeq_injective : Function.Injective qSeq := by
        intro m n hmn
        have hVal : (qSeq m).1 = (qSeq n).1 := congrArg Subtype.val hmn
        change (1 : ℚ) / (m + 2) = (1 : ℚ) / (n + 2) at hVal
        have hmn_den : (m + 2 : ℚ) = (n + 2 : ℚ) := by
          have hinv : ((m + 2 : ℚ)⁻¹) = ((n + 2 : ℚ)⁻¹) := by simpa [one_div] using hVal
          exact inv_injective hinv
        have hNat : m + 2 = n + 2 := by exact_mod_cast hmn_den
        omega
      have hPairwiseSeq : Pairwise (fun m n : ℕ => Disjoint (T (qSeq m).1) (T (qSeq n).1)) := by
        intro m n hmn
        exact disjoint_T_of_ne (fun hEq => hmn (qSeq_injective (Subtype.ext hEq)))
      have hPairwiseAeSeq :
          Pairwise (fun m n : ℕ =>
            MeasureTheory.AEDisjoint (MeasureTheory.volume : MeasureTheory.Measure ℝ)
              (T (qSeq m).1) (T (qSeq n).1)) := by
        intro m n hmn
        exact (hPairwiseSeq hmn).aedisjoint
      have hUSeq_top :
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ n : ℕ, T (qSeq n).1) = ⊤ := by
        calc
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ n : ℕ, T (qSeq n).1)
              = ∑' n : ℕ, (MeasureTheory.volume : MeasureTheory.Measure ℝ) (T (qSeq n).1) :=
                  MeasureTheory.measure_iUnion₀ hPairwiseAeSeq (fun n => hT_null (qSeq n).1)
          _ = ∑' n : ℕ, (MeasureTheory.volume : MeasureTheory.Measure ℝ) E := by simp [hT_measure]
          _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hZero
      have hSeqSubset : (⋃ n : ℕ, T (qSeq n).1) ⊆ Set.Icc (-1 : ℝ) 2 := by
        intro x hx
        have hxQ0 : x ∈ ⋃ q : Q0, T q.1 := by
          rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
          exact Set.mem_iUnion.2 ⟨qSeq n, hn⟩
        exact union_Q0_subset_Icc hxQ0
      have hUSeq_lt_top :
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) (⋃ n : ℕ, T (qSeq n).1) < ⊤ := by
        have hIcc_lt_top :
            (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc (-1 : ℝ) 2) < ⊤ := by
          simp [Real.volume_Icc]
        exact lt_of_le_of_lt (MeasureTheory.measure_mono hSeqSubset) hIcc_lt_top
      have : (⊤ : ENNReal) < ⊤ := by
        rw [hUSeq_top] at hUSeq_lt_top
        exact hUSeq_lt_top
      exact lt_irrefl _ this
  exact ⟨E, E_subset_Icc, hE_not_null⟩

namespace Real

/-- A linear self-equivalence of `Fin n → ℝ` pushes Lebesgue volume forward to
Lebesgue volume scaled by the absolute value of the inverse of its determinant. -/
public theorem map_linearEquiv_volume_pi_eq_smul_volume_pi (n : ℕ)
    (L : (Fin n → ℝ) ≃ₗ[ℝ] Fin n → ℝ) :
    MeasureTheory.Measure.map L (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) =
      ENNReal.ofReal (abs (LinearEquiv.det L)⁻¹) • MeasureTheory.volume := by
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := IsUnit.ne_zero L.isUnit_det'
  simpa only [LinearEquiv.coe_toLinearMap, Units.val_inv_eq_inv_val, LinearEquiv.coe_det] using
    (map_linearMap_volume_pi_eq_smul_volume_pi (f := L.toLinearMap) hdet)

/-- The volume of a function-order open interval over a nonempty finite real coordinate
type is the product of the nonnegative coordinate lengths. -/
public theorem volume_Ioo_pi {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ} :
    MeasureTheory.volume (Set.Ioo a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  exact (MeasureTheory.measure_congr MeasureTheory.Ioo_ae_eq_Icc).trans volume_Icc_pi

/-- If a half-open coordinate rectangle in `Fin n → ℝ` is contained in the union of a
sequence of half-open coordinate rectangles, its Lebesgue volume is at most the sum of
their volumes. -/
public theorem volume_pi_Ioc_le_tsum_of_cover
    {n : ℕ} {a b : Fin n → ℝ} (coverA coverB : ℕ → Fin n → ℝ)
    (hcover :
      Set.univ.pi (fun i ↦ Set.Ioc (a i) (b i)) ⊆
        ⋃ k, Set.univ.pi (fun i ↦ Set.Ioc (coverA k i) (coverB k i))) :
    MeasureTheory.volume (Set.univ.pi (fun i ↦ Set.Ioc (a i) (b i))) ≤
      ∑' k, MeasureTheory.volume (Set.univ.pi (fun i ↦ Set.Ioc (coverA k i) (coverB k i))) := by
  calc
    MeasureTheory.volume (Set.univ.pi (fun i ↦ Set.Ioc (a i) (b i))) ≤
        MeasureTheory.volume (⋃ k, Set.univ.pi (fun i ↦ Set.Ioc (coverA k i) (coverB k i))) :=
      MeasureTheory.measure_mono hcover
    _ ≤ ∑' k, MeasureTheory.volume (Set.univ.pi (fun i ↦ Set.Ioc (coverA k i) (coverB k i))) :=
      MeasureTheory.measure_iUnion_le _

/-- The closed cube with side length `r⁻¹`, for a nonnegative real `r`, has volume
`ENNReal.ofReal (r ^ (-(n : ℤ)))` in dimension `n`, including dimension zero. -/
public theorem volume_Icc_pi_inv (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    MeasureTheory.volume
        (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => r⁻¹)) =
      ENNReal.ofReal (r ^ (-(n : ℤ))) := by
  calc
    MeasureTheory.volume
        (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => r⁻¹)) =
        ENNReal.ofReal (r⁻¹) ^ n := by
          simp [volume_Icc_pi]
    _ = ENNReal.ofReal ((r⁻¹) ^ n) := (ENNReal.ofReal_pow (inv_nonneg.mpr hr) n).symm
    _ = ENNReal.ofReal (r ^ (-(n : ℤ))) := by
      rw [inv_pow, zpow_neg, zpow_natCast]

/-- In positive dimension, the function-order open interval from zero to the constant
vector `r⁻¹`, for a nonnegative real `r`, has volume `ENNReal.ofReal (r ^ (-(n : ℤ)))`. -/
public theorem volume_Ioo_pi_inv (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hn : 0 < n) :
    MeasureTheory.volume
        (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => r⁻¹)) =
      ENNReal.ofReal (r ^ (-(n : ℤ))) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hn)
  | succ n =>
      rw [volume_Ioo_pi, ← volume_Icc_pi]
      exact volume_Icc_pi_inv (n + 1) r hr

end Real

namespace MeasureTheory.Lebesgue

/-- Continuity from below for Lebesgue volume along an increasing sequence of null-measurable sets.-/
public theorem tendsto_volume_iUnion_atTop
    (n : ℕ) (A : ℕ → Set (Fin n → ℝ))
    (h_measurable : ∀ j, NullMeasurableSet (A j)
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)))
    (h_step : ∀ j, A j ⊆ A (j + 1)) :
    Filter.Tendsto
      (fun j : ℕ => (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) (A j))
      Filter.atTop
      (nhds ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) (⋃ j, A j))) := by
  let _ := h_measurable
  have h_mono : Monotone A := monotone_nat_of_le_succ h_step
  convert (MeasureTheory.tendsto_measure_iUnion_atTop
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))) h_mono) using 1 <;> rfl

/-- Continuity from above for completed Lebesgue volume along a decreasing measurable sequence.-/
public theorem tendsto_volume_completion_iInter_atTop
    (n : ℕ)
    (A : ℕ → Set (MeasureTheory.NullMeasurableSpace (Fin n → ℝ)
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))))
    (h_measurable : ∀ j, MeasurableSet (A j))
    (h_step : ∀ j, A (j + 1) ⊆ A j)
    (h_finite : MeasureTheory.volume.completion (A 0) < ⊤) :
    Filter.Tendsto
      (fun j : ℕ => MeasureTheory.volume.completion (A j))
      Filter.atTop
      (nhds (MeasureTheory.volume.completion (⋂ j, A j))) := by
  have h_antitone : Antitone A := antitone_nat_of_succ_le h_step
  have h_null : ∀ j, NullMeasurableSet (A j)
      (MeasureTheory.volume.completion : MeasureTheory.Measure
        (MeasureTheory.NullMeasurableSpace (Fin n → ℝ)
          (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)))) :=
    fun j => (h_measurable j).nullMeasurableSet
  have h_exists_finite : ∃ i, (MeasureTheory.volume.completion : MeasureTheory.Measure
      (MeasureTheory.NullMeasurableSpace (Fin n → ℝ)
        (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)))) (A i) ≠ ⊤ :=
    ⟨0, ne_of_lt h_finite⟩
  convert (MeasureTheory.tendsto_measure_iInter_atTop
      (μ := (MeasureTheory.volume.completion : MeasureTheory.Measure
        (MeasureTheory.NullMeasurableSpace (Fin n → ℝ)
          (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)))))
      h_null h_antitone h_exists_finite) using 1 <;> rfl

/-- Closed inverse-power box volume for an integer side parameter.-/
public theorem volume_Icc_pi_inv_int (n : ℕ) (q : ℤ) (hq : 1 < q) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
      (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
      ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ))) := by
  exact Real.volume_Icc_pi_inv n (q : ℝ) (by exact_mod_cast (le_of_lt (lt_trans Int.zero_lt_one hq)))

/-- Positive-dimensional open and closed inverse-power box volume identities.-/
public theorem volume_Ioo_Icc_pi_inv_int (n : ℕ) (q : ℤ) (hq : 1 < q) (hn : 0 < n) :
    ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
      (Set.Ioo (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) ∧
    ((MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ))
      (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (q : ℝ)⁻¹)) =
        ENNReal.ofReal ((q : ℝ) ^ (-(n : ℤ)))) := by
  exact ⟨Real.volume_Ioo_pi_inv n (q : ℝ)
      (by exact_mod_cast (le_of_lt (lt_trans Int.zero_lt_one hq))) hn,
    volume_Icc_pi_inv_int n q hq⟩

/-- Measurability and product formula for a coordinatewise closed box.-/
public theorem volume_Icc_pi_eq_of_le (n : ℕ) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i) :
    MeasurableSet (Set.Icc a b) ∧
      (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) (Set.Icc a b) =
        ENNReal.ofReal (∏ i, (b i - a i)) := by
  have hMeasurable : MeasurableSet (Set.Icc a b) := isClosed_Icc.measurableSet
  have hNonneg : ∀ i : Fin n, 0 ≤ b i - a i := fun i => sub_nonneg.mpr (h i)
  have hVolumeIcc : (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) (Set.Icc a b) =
      ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
    simpa using (Real.volume_Icc_pi (a := a) (b := b))
  have hProd : (∏ i : Fin n, ENNReal.ofReal (b i - a i)) =
      ENNReal.ofReal (∏ i : Fin n, (b i - a i)) := by
    symm
    simpa using (ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
      (f := fun i : Fin n => b i - a i) (fun i hi => hNonneg i))
  exact ⟨hMeasurable, hVolumeIcc.trans hProd⟩

/-- The symmetric half-open intervals `(-(n + 1), n + 1]` have finite Lebesgue measure
and exhaust the real line. -/
private def volume_finiteSpanningSetsIn_ioc :
    (volume : Measure ℝ).FiniteSpanningSetsIn
      {S : Set ℝ | ∃ l u, l < u ∧ Set.Ioc l u = S} := by
  refine ⟨fun n ↦ Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), ?_, ?_, ?_⟩
  · intro n
    refine ⟨-((n : ℝ) + 1), (n : ℝ) + 1, ?_, rfl⟩
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro n
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine ⟨n, ?_, ?_⟩
    · have hx : -|x| ≤ x := neg_abs_le x
      linarith
    · have hx : x ≤ |x| := le_abs_self x
      linarith

/-- On the Borel space `Fin n → ℝ`, Lebesgue measure is the unique measure whose value
on every half-open rectangle `∏ i, (a i, b i]` with `a i < b i` in each coordinate is
the product of the side lengths. -/
public theorem existsUnique_measure_pi_Ioc (n : ℕ) :
    ∃! μ : Measure (Fin n → ℝ),
      ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
        μ (Set.univ.pi fun i ↦ Set.Ioc (a i) (b i)) = ∏ i, ENNReal.ofReal (b i - a i) := by
  refine ⟨volume, ?_, ?_⟩
  · intro a b _
    exact Real.volume_pi_Ioc
  · intro μ hμ
    have hpi : Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) = μ := by
      refine Measure.pi_eq_generateFrom
        (C := fun _ ↦ {S : Set ℝ | ∃ l u, l < u ∧ Set.Ioc l u = S})
        (fun _ ↦ (borel_eq_generateFrom_Ioc ℝ).symm)
        (fun _ ↦ isPiSystem_Ioc (fun x : ℝ ↦ x) (fun x : ℝ ↦ x))
        (fun _ ↦ volume_finiteSpanningSetsIn_ioc) ?_
      intro s hs
      choose a b hab hEq using hs
      have hrect : Set.univ.pi s = Set.univ.pi (fun i ↦ Set.Ioc (a i) (b i)) :=
        congrArg (Set.univ.pi) (funext fun i ↦ (hEq i).symm)
      rw [hrect]
      calc
        μ (Set.univ.pi fun i ↦ Set.Ioc (a i) (b i)) = ∏ i, ENNReal.ofReal (b i - a i) :=
          hμ a b hab
        _ = ∏ i, volume (s i) := by
          congr with i
          rw [← hEq i, Real.volume_Ioc]
    calc
      μ = Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) := hpi.symm
      _ = volume := volume_pi.symm

/-- An almost-everywhere measurable density that is positive almost everywhere induces
the same almost-everywhere filter as real Lebesgue measure. -/
public theorem ae_withDensity_eq_of_ae_pos (f : ℝ → ENNReal)
    (hf : AEMeasurable f volume) (hpos : ∀ᵐ x ∂volume, 0 < f x) :
    ae (volume.withDensity f) = ae volume := by
  refine Measure.ae_eq_iff_mutually_absolutelyContinuous.mpr
    ⟨withDensity_absolutelyContinuous volume f, withDensity_absolutelyContinuous' hf ?_⟩
  filter_upwards [hpos] with x hx
  exact ne_of_gt hx

-- Proof sketch: the set where `f = 0` has zero mass for `volume.withDensity f`; if that set has
-- positive Lebesgue measure, then `volume` cannot be absolutely continuous with respect to the
-- density measure.
/-- Real Lebesgue measure is not absolutely continuous with respect to the measure induced by
an almost-everywhere measurable density whose zero set has positive Lebesgue measure. -/
public theorem not_absolutelyContinuous_withDensity_of_zero_set (f : ℝ → ENNReal)
    (hf : AEMeasurable f volume) (hzero : 0 < volume {x | f x = 0}) :
    ¬ volume ≪ volume.withDensity f := by
  intro h
  have hdisj : {x | f x ≠ 0} ∩ {x | f x = 0} = ∅ := by
    ext x
    simp
  have h_withDensity_zero : volume.withDensity f {x | f x = 0} = 0 := by
    rw [withDensity_apply_eq_zero' hf]
    simp [hdisj]
  have h_volume_zero : volume {x | f x = 0} = 0 := h h_withDensity_zero
  exact (not_lt_of_ge (le_of_eq h_volume_zero)) hzero

end MeasureTheory.Lebesgue
