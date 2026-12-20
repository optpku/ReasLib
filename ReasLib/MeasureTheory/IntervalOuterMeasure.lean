/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.OfFunction
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Outer measure from open intervals

The interval cost on the real line assigns an open interval its length and
assigns infinite cost to sets outside that family. Its outer-measure envelope
dominates Lebesgue outer measure and gives closed intervals their length.
Countable sets are null, so deleting the rationals leaves outer measure one in
the closed unit interval and infinite outer measure on the whole real line.
-/

@[expose] public section

open scoped BigOperators

/-- The interval cost of a set equal to an open real interval is `ENNReal.ofReal` of the length of
a selected endpoint pair, truncating nonpositive lengths to zero; it is infinite for other
sets. -/
noncomputable def intervalLength (s : Set ℝ) : ENNReal :=
  @dite ENNReal (∃ p : ℝ × ℝ, s = Set.Ioo p.1 p.2)
    (Classical.propDecidable _)
    (fun hIoo =>
      let p := Classical.choose hIoo
      ENNReal.ofReal (p.2 - p.1))
    (fun _ => ⊤)

/-- The interval-length function sends the empty set to zero. -/
lemma intervalLength_empty : intervalLength (∅ : Set ℝ) = 0 := by
  let hIoo : ∃ p : ℝ × ℝ, (∅ : Set ℝ) = Set.Ioo p.1 p.2 := ⟨(0, 0), by simp⟩
  rw [intervalLength, dite_eq_left hIoo]
  let p : ℝ × ℝ := Classical.choose hIoo
  have hp : (∅ : Set ℝ) = Set.Ioo p.1 p.2 := by
    simpa [p] using (Classical.choose_spec hIoo)
  have hle : p.2 ≤ p.1 := by
    exact not_lt.mp ((Set.Ioo_eq_empty_iff.mp hp.symm))
  have hnonpos : p.2 - p.1 ≤ 0 := sub_nonpos.mpr hle
  have hofReal : ENNReal.ofReal (p.2 - p.1) = 0 := ENNReal.ofReal_eq_zero.mpr hnonpos
  simpa [p] using hofReal

/-- The outer measure on `ℝ` constructed from open-interval length by taking the outer-measure
envelope of the interval cost. -/
noncomputable def intervalOuterMeasure : MeasureTheory.OuterMeasure ℝ :=
  MeasureTheory.OuterMeasure.ofFunction intervalLength intervalLength_empty

/-- The outer measure induced by Lebesgue volume on `ℝ` is pointwise bounded above by
`intervalLength`. -/
lemma volume_le_intervalLength
    (s : Set ℝ) :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure s) ≤ intervalLength s := by
  by_cases hIoo : ∃ p : ℝ × ℝ, s = Set.Ioo p.1 p.2
  · let p : ℝ × ℝ := Classical.choose hIoo
    have hs : s = Set.Ioo p.1 p.2 := Classical.choose_spec hIoo
    have hEq : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure s) = intervalLength s := by
      calc
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure s)
            = ENNReal.ofReal (p.2 - p.1) := by
              rw [MeasureTheory.Measure.toOuterMeasure_apply, hs, Real.volume_Ioo]
        _ = intervalLength s := by
              rw [intervalLength, dite_eq_left hIoo]
    exact hEq.le
  · rw [intervalLength, dite_eq_right hIoo]
    exact le_top

/-- The outer measure from Lebesgue volume is bounded above by the one-dimensional interval-cover
outer measure. -/
lemma volumeOuterMeasure_le_intervalOuterMeasure :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) ≤ intervalOuterMeasure := by
  rw [intervalOuterMeasure]
  exact (MeasureTheory.OuterMeasure.le_ofFunction).2
    volume_le_intervalLength

/-- Lebesgue volume viewed as an outer measure gives infinite mass to `ℝ`. -/
private lemma IntervalOuterMeasure.volumeOuterMeasure_univ :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.univ : Set ℝ) = ⊤ := by
  rw [MeasureTheory.Measure.toOuterMeasure_apply, Real.volume_univ]

/-- The interval-cover outer measure of the whole real line is infinite. -/
theorem intervalOuterMeasure_univ :
    intervalOuterMeasure (Set.univ : Set ℝ) = ⊤ := by
  apply top_unique
  calc
    ⊤ = ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure (Set.univ : Set ℝ)) := by
      symm
      exact IntervalOuterMeasure.volumeOuterMeasure_univ
    _ ≤ intervalOuterMeasure (Set.univ : Set ℝ) :=
      volumeOuterMeasure_le_intervalOuterMeasure (Set.univ : Set ℝ)

/-- `intervalLength` agrees with `Real.volume` on open intervals. -/
lemma intervalLength_Ioo
    (a b : ℝ) :
    intervalLength (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  let hIoo : ∃ p : ℝ × ℝ, Set.Ioo a b = Set.Ioo p.1 p.2 := ⟨(a, b), rfl⟩
  let p : ℝ × ℝ := Classical.choose hIoo
  have hp : Set.Ioo a b = Set.Ioo p.1 p.2 := Classical.choose_spec hIoo
  calc
    intervalLength (Set.Ioo a b) = ENNReal.ofReal (p.2 - p.1) := by
      rw [intervalLength, dite_eq_left hIoo]
    _ = (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Ioo p.1 p.2) := by
      rw [Real.volume_Ioo]
    _ = (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Ioo a b) := by
      rw [← hp]
    _ = ENNReal.ofReal (b - a) := by
      rw [Real.volume_Ioo]

/-- Each singleton has arbitrarily small one-dimensional outer-measure upper bounds. -/
private lemma IntervalOuterMeasure.singleton_le_of_pos
    (x ε : ℝ) (hε : 0 < ε) :
    intervalOuterMeasure ({x} : Set ℝ) ≤ ENNReal.ofReal ε := by
  have hSubset : ({x} : Set ℝ) ⊆ Set.Ioo (x - ε / 2) (x + ε / 2) := by
    intro y hy
    have hyx : y = x := by simpa using hy
    subst hyx
    constructor <;> linarith
  have hMono :
      intervalOuterMeasure ({x} : Set ℝ) ≤
        intervalOuterMeasure (Set.Ioo (x - ε / 2) (x + ε / 2)) :=
    intervalOuterMeasure.mono hSubset
  have hOfFunctionLe :
      intervalOuterMeasure (Set.Ioo (x - ε / 2) (x + ε / 2)) ≤
        intervalLength (Set.Ioo (x - ε / 2) (x + ε / 2)) := by
    rw [intervalOuterMeasure]
    exact MeasureTheory.OuterMeasure.ofFunction_le
      (m := intervalLength) (m_empty := intervalLength_empty)
      (Set.Ioo (x - ε / 2) (x + ε / 2))
  have hInterval :
      intervalLength (Set.Ioo (x - ε / 2) (x + ε / 2)) = ENNReal.ofReal ε := by
    calc
      intervalLength (Set.Ioo (x - ε / 2) (x + ε / 2))
          = ENNReal.ofReal ((x + ε / 2) - (x - ε / 2)) :=
            intervalLength_Ioo (x - ε / 2) (x + ε / 2)
      _ = ENNReal.ofReal ε := by
        congr 1
        ring
  exact le_trans hMono (hOfFunctionLe.trans_eq hInterval)

/-- Every singleton has zero one-dimensional outer measure. -/
lemma intervalOuterMeasure_singleton
    (x : ℝ) :
    intervalOuterMeasure ({x} : Set ℝ) = 0 := by
  have hLeZero : intervalOuterMeasure ({x} : Set ℝ) ≤ 0 := by
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε _hfinite
    have hεReal : (0 : ℝ) < ε := by
      exact_mod_cast hε
    have hLeEps :
        intervalOuterMeasure ({x} : Set ℝ) ≤ ENNReal.ofReal (ε : ℝ) :=
      IntervalOuterMeasure.singleton_le_of_pos x ε hεReal
    calc
      intervalOuterMeasure ({x} : Set ℝ) ≤ ENNReal.ofReal (ε : ℝ) := hLeEps
      _ = (ε : ENNReal) := by simp
      _ = (0 : ENNReal) + (ε : ENNReal) := by simp
  exact le_antisymm hLeZero bot_le

/-- Every countable subset of `ℝ` has zero one-dimensional outer measure. -/
lemma intervalOuterMeasure_countable
    (A : Set ℝ) (hA : A.Countable) :
    intervalOuterMeasure A = 0 := by
  refine (MeasureTheory.measure_null_iff_singleton
    (μ := intervalOuterMeasure) hA).2 ?_
  intro x hx
  exact intervalOuterMeasure_singleton x

/-- Every countable subset of `ℝ` has interval-cover outer measure zero; in particular the range of
the rational coercion has outer measure zero. -/
theorem intervalOuterMeasure_countable_and_rat :
    (∀ A : Set ℝ, A.Countable → intervalOuterMeasure A = 0) ∧
      intervalOuterMeasure (Set.range ((↑) : ℚ → ℝ)) = 0 := by
  constructor
  · intro A hA
    exact intervalOuterMeasure_countable A hA
  · exact intervalOuterMeasure_countable
      (Set.range ((↑) : ℚ → ℝ))
      (Set.countable_range (f := ((↑) : ℚ → ℝ)))


/-- The interval-cover outer measure of a closed real interval is its nonnegative length. -/
theorem intervalOuterMeasure_Icc (a b : ℝ) :
    intervalOuterMeasure (Set.Icc a b) = ENNReal.ofReal (b - a) := by
  by_cases hab : a ≤ b
  · apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add ?_
      intro ε hε _hfinite
      have hεReal : (0 : ℝ) < ε := by exact_mod_cast hε
      have hSubset : Set.Icc a b ⊆ Set.Ioo (a - ε / 2) (b + ε / 2) := by
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      calc
        intervalOuterMeasure (Set.Icc a b)
            ≤ intervalOuterMeasure (Set.Ioo (a - ε / 2) (b + ε / 2)) :=
          intervalOuterMeasure.mono hSubset
        _ ≤ intervalLength (Set.Ioo (a - ε / 2) (b + ε / 2)) := by
          rw [intervalOuterMeasure]
          exact MeasureTheory.OuterMeasure.ofFunction_le _
        _ = ENNReal.ofReal ((b - a) + ε) := by
          rw [intervalLength_Ioo]
          congr 1
          ring
        _ = ENNReal.ofReal (b - a) + (ε : ENNReal) := by
          rw [ENNReal.ofReal_add (sub_nonneg.mpr hab) hεReal.le]
          simp
    · rw [← Real.volume_Icc, ← MeasureTheory.Measure.toOuterMeasure_apply]
      exact volumeOuterMeasure_le_intervalOuterMeasure (Set.Icc a b)
  · rw [Set.Icc_eq_empty hab, MeasureTheory.measure_empty,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hab)))]

/-- Removing the rational numbers leaves infinite interval-cover outer measure on the real line
and interval-cover outer measure one on the closed unit interval. -/
theorem intervalOuterMeasure_rat_compl :
    intervalOuterMeasure ((Set.univ : Set ℝ) \ Set.range ((↑) : ℚ → ℝ)) = ⊤ ∧
      intervalOuterMeasure (Set.Icc (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) = 1 := by
  have hQ : intervalOuterMeasure (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    intervalOuterMeasure_countable _ (Set.countable_range (f := ((↑) : ℚ → ℝ)))
  constructor
  · rw [MeasureTheory.measure_sdiff_null hQ, intervalOuterMeasure_univ]
  · rw [MeasureTheory.measure_sdiff_null hQ, intervalOuterMeasure_Icc, sub_zero, ENNReal.ofReal_one]
