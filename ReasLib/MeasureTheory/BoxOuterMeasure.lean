/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.OfFunction

/-!
# Outer measure from open coordinate boxes

An open coordinate box in finite-dimensional real coordinate space has
volume given by the product of its side lengths. The sequence-cover cost
is the infimum of total box volumes over sequences covering the set, with
a separate zero value for the empty set. Its outer-measure envelope defines
`boxOuterMeasure` and bounds Lebesgue volume from above.

In positive dimension the outer measure agrees with the product volume on
open boxes. The module also gives lower bounds for closed-box covers. In
dimension zero every open box is the whole singleton space and has volume
one, so each sequence covering a nonempty set has infinite cost.
-/

@[expose] public section

open scoped BigOperators

/-- An open coordinate box specified by real endpoints with weak lower-to-upper bounds. -/
structure OpenBox (n : ℕ) where
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  lower_le_upper : ∀ i, lower i ≤ upper i

/-- The set of points lying strictly between the endpoints in every coordinate. -/
def OpenBox.toSet {n : ℕ} (B : OpenBox n) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Ioo (B.lower i) (B.upper i)}

/-- Membership in an open coordinate box is equivalent to strict bounds in every coordinate. -/
@[simp] lemma OpenBox.mem_toSet {n : ℕ} (B : OpenBox n) (x : Fin n → ℝ) :
    x ∈ B.toSet ↔ ∀ i, x i ∈ Set.Ioo (B.lower i) (B.upper i) :=
  Iff.rfl

/-- The real product of the coordinate side lengths, with empty product equal to one. -/
def OpenBox.volume {n : ℕ} (B : OpenBox n) : ℝ :=
  ∏ i, (B.upper i - B.lower i)

/-- A family of open coordinate boxes covers a set when their union contains it. -/
def IsCoveredByBoxes {n : ℕ} (Ω : Set (Fin n → ℝ)) {J : Type*} (B : J → OpenBox n) : Prop :=
  Ω ⊆ ⋃ j, (B j).toSet

/-- A family of open boxes covers a set exactly when the set is contained in their union. -/
lemma isCoveredByBoxes_iff {n : ℕ} (Ω : Set (Fin n → ℝ)) {J : Type*}
    (B : J → OpenBox n) :
    IsCoveredByBoxes Ω B ↔ Ω ⊆ ⋃ j, (B j).toSet :=
  Iff.rfl

/-- The cost of a set is zero if it is empty, and otherwise the infimum of total
volumes over sequences of open boxes covering it. -/
noncomputable def boxOuterMeasureCoverCost (d : ℕ) (Ω : Set (Fin d → ℝ)) : ENNReal :=
  @ite ENNReal (Ω = (∅ : Set (Fin d → ℝ)))
    (show Decidable (Ω = (∅ : Set (Fin d → ℝ))) from
      (Classical.decEq (α := Set (Fin d → ℝ)) Ω (∅ : Set (Fin d → ℝ))))
    0
    (sInf
      {r : ENNReal |
        ∃ C : ℕ → OpenBox d,
          IsCoveredByBoxes Ω C ∧ r = ∑' j, ENNReal.ofReal ((C j).volume)})

/-- The normalized sequence-cover cost of the empty set is zero. -/
lemma boxOuterMeasureCoverCost_empty (d : ℕ) :
    boxOuterMeasureCoverCost d ∅ = 0 := by
  simp [boxOuterMeasureCoverCost]

/-- On nonempty sets, the normalized cover-cost agrees with the raw cover infimum. -/
lemma boxOuterMeasureCoverCost_eq_rawInf_of_nonempty
    {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : Ω.Nonempty) :
    boxOuterMeasureCoverCost d Ω =
      sInf
        {r : ENNReal |
          ∃ C : ℕ → OpenBox d,
            IsCoveredByBoxes Ω C ∧ r = ∑' j, ENNReal.ofReal ((C j).volume)} := by
  simp [boxOuterMeasureCoverCost, hΩ.ne_empty]

/-- The outer-measure envelope of the empty-normalized cost of covers by sequences
of open coordinate boxes. In dimension zero the universal set has infinite outer measure. -/
noncomputable def boxOuterMeasure (d : ℕ) : MeasureTheory.OuterMeasure (Fin d → ℝ) :=
  MeasureTheory.OuterMeasure.ofFunction
    (boxOuterMeasureCoverCost d)
    (boxOuterMeasureCoverCost_empty d)

/-- The outer measure of a set is the infimum of sums of normalized sequence-cover
costs over all sequences of sets covering it. -/
lemma boxOuterMeasure_apply (d : ℕ) (Ω : Set (Fin d → ℝ)) :
    boxOuterMeasure d Ω =
      ⨅ (t : ℕ → Set (Fin d → ℝ)) (_ : Ω ⊆ ⋃ i, t i),
        ∑' n, boxOuterMeasureCoverCost d (t n) := by
  simpa [boxOuterMeasure] using
    (MeasureTheory.OuterMeasure.ofFunction_apply
      (m := boxOuterMeasureCoverCost d)
      (m_empty := boxOuterMeasureCoverCost_empty d)
      (s := Ω))

/-- The Lebesgue volume of an open coordinate box is its product volume. -/
lemma OpenBox.measure_toSet
    {d : ℕ} (B : OpenBox d) :
    MeasureTheory.volume (B.toSet) = ENNReal.ofReal (B.volume) := by
  have hset : B.toSet = Set.pi Set.univ (fun i => Set.Ioo (B.lower i) (B.upper i)) := by
    ext x
    simp [OpenBox.toSet]
  rw [hset, OpenBox.volume, Real.volume_pi_Ioo]
  symm
  exact ENNReal.ofReal_prod_of_nonneg
    (s := Finset.univ)
    (f := fun i : Fin d => B.upper i - B.lower i)
    (fun i _ => sub_nonneg.mpr (B.lower_le_upper i))

/-- Lebesgue volume is bounded above by the normalized sequence-cover cost. -/
lemma volume_le_boxOuterMeasureCoverCost
    {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    MeasureTheory.volume Ω ≤ boxOuterMeasureCoverCost d Ω := by
  by_cases hΩ : Ω = ∅
  · simp [boxOuterMeasureCoverCost, hΩ]
  · have hΩne : Ω ≠ ∅ := hΩ
    simp [boxOuterMeasureCoverCost, hΩne]
    intro r C hcover hr
    rw [hr]
    calc
      MeasureTheory.volume Ω ≤ MeasureTheory.volume (⋃ j, (C j).toSet) :=
        MeasureTheory.measure_mono hcover
      _ ≤ ∑' j, MeasureTheory.volume ((C j).toSet) := by
        simpa using
          (MeasureTheory.measure_iUnion_le (μ := MeasureTheory.volume)
            (s := fun j => (C j).toSet))
      _ = ∑' j, ENNReal.ofReal ((C j).volume) := by
        refine tsum_congr ?_
        intro j
        exact OpenBox.measure_toSet (B := C j)

/-- Lebesgue volume is bounded above by the outer measure generated by sequence covers. -/
lemma volume_le_boxOuterMeasure
    {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    MeasureTheory.volume Ω ≤ boxOuterMeasure d Ω := by
  have hle :
      (MeasureTheory.volume.toOuterMeasure : MeasureTheory.OuterMeasure (Fin d → ℝ)) ≤
        boxOuterMeasure d := by
    refine
      (MeasureTheory.OuterMeasure.le_ofFunction
        (m := boxOuterMeasureCoverCost d)
        (m_empty := boxOuterMeasureCoverCost_empty d)
        (μ := (MeasureTheory.volume.toOuterMeasure : MeasureTheory.OuterMeasure (Fin d → ℝ)))).2
        ?_
    intro s
    simpa using volume_le_boxOuterMeasureCoverCost (d := d) s
  exact hle Ω

/-- The product volume of an open box is bounded above by the sum of the volumes
of any sequence of open boxes covering it. -/
lemma OpenBox.volume_le_coverSum
    {d : ℕ} (B : OpenBox d) (C : ℕ → OpenBox d)
    (hcover : IsCoveredByBoxes (B.toSet) C) :
    ENNReal.ofReal (B.volume) ≤ ∑' j, ENNReal.ofReal ((C j).volume) := by
  have hmono : MeasureTheory.volume (B.toSet) ≤ MeasureTheory.volume (⋃ j, (C j).toSet) :=
    MeasureTheory.measure_mono hcover
  have hsub :
      MeasureTheory.volume (⋃ j, (C j).toSet) ≤ ∑' j, MeasureTheory.volume ((C j).toSet) := by
    simpa using
      (MeasureTheory.measure_iUnion_le (μ := MeasureTheory.volume) (s := fun j => (C j).toSet))
  calc
    ENNReal.ofReal (B.volume) = MeasureTheory.volume (B.toSet) := by
      exact (OpenBox.measure_toSet (B := B)).symm
    _ ≤ MeasureTheory.volume (⋃ j, (C j).toSet) := hmono
    _ ≤ ∑' j, MeasureTheory.volume ((C j).toSet) := hsub
    _ = ∑' j, ENNReal.ofReal ((C j).volume) := by
      refine tsum_congr ?_
      intro j
      exact OpenBox.measure_toSet (B := C j)

/-- The positive-dimensional open box whose lower and upper endpoints are all zero. -/
def OpenBox.zero (d : ℕ) : OpenBox (d + 1) where
  lower := fun _ => 0
  upper := fun _ => 0
  lower_le_upper := fun _ => le_rfl

/-- The positive-dimensional open box with all endpoints zero has volume zero. -/
lemma OpenBox.volume_zero (d : ℕ) :
    (OpenBox.zero d).volume = 0 := by
  simp [OpenBox.zero, OpenBox.volume]

/-- In positive dimension, the outer measure of an open coordinate box equals its
product volume. -/
lemma boxOuterMeasure_toSet
    (d : ℕ) (B : OpenBox (d + 1)) :
    boxOuterMeasure (d + 1) (B.toSet) = ENNReal.ofReal (B.volume) := by
  let Z : OpenBox (d + 1) := OpenBox.zero d
  let C : ℕ → OpenBox (d + 1) := fun j => if j = 0 then B else Z
  have hcoverC : IsCoveredByBoxes (B.toSet) C := by
    intro x hx
    refine Set.mem_iUnion.mpr ?_
    refine ⟨0, ?_⟩
    simpa [C] using hx
  have hsumC : (∑' j, ENNReal.ofReal ((C j).volume)) = ENNReal.ofReal (B.volume) := by
    rw [tsum_eq_single 0]
    · simp [C]
    · intro j hj
      simp [C, hj, Z, OpenBox.volume_zero]
  have hCoverCostUpper :
      boxOuterMeasureCoverCost (d + 1) (B.toSet) ≤ ENNReal.ofReal (B.volume) := by
    by_cases hB : B.toSet = ∅
    · simp [boxOuterMeasureCoverCost, hB]
    · simp [boxOuterMeasureCoverCost, hB]
      refine sInf_le ?_
      exact ⟨C, hcoverC, hsumC.symm⟩
  have hUpper : boxOuterMeasure (d + 1) (B.toSet) ≤ ENNReal.ofReal (B.volume) := by
    have hOfLe :
        boxOuterMeasure (d + 1) (B.toSet) ≤ boxOuterMeasureCoverCost (d + 1) (B.toSet) := by
      simpa [boxOuterMeasure] using
        (MeasureTheory.OuterMeasure.ofFunction_le
          (m := boxOuterMeasureCoverCost (d + 1))
          (m_empty := boxOuterMeasureCoverCost_empty (d + 1))
          (s := B.toSet))
    exact le_trans hOfLe hCoverCostUpper
  have hLower : ENNReal.ofReal (B.volume) ≤ boxOuterMeasure (d + 1) (B.toSet) := by
    calc
      ENNReal.ofReal (B.volume) = MeasureTheory.volume (B.toSet) := by
        symm
        exact OpenBox.measure_toSet (B := B)
      _ ≤ boxOuterMeasure (d + 1) (B.toSet) :=
        volume_le_boxOuterMeasure (d := d + 1) (Ω := B.toSet)
  exact le_antisymm hUpper hLower

/-- Every nonempty set in dimension zero has infinite normalized sequence-cover cost. -/
lemma boxOuterMeasureCoverCost_zeroDim_eq_top
    {Ω : Set (Fin 0 → ℝ)} (hΩ : Ω.Nonempty) :
    boxOuterMeasureCoverCost 0 Ω = (⊤ : ENNReal) := by
  have hΩne : Ω ≠ ∅ := hΩ.ne_empty
  simp [boxOuterMeasureCoverCost, hΩne]
  intro r C _ hr
  rw [hr]
  have hconst :
      (fun j : ℕ => ENNReal.ofReal ((C j).volume)) = fun _ : ℕ => (1 : ENNReal) := by
    funext j
    simp [OpenBox.volume]
  rw [hconst, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

/-- The universal set in dimension zero has infinite outer measure under sequence covers. -/
lemma boxOuterMeasure_zero_univ :
    boxOuterMeasure 0 (Set.univ : Set (Fin 0 → ℝ)) = ⊤ := by
  have hTopLe : (⊤ : ENNReal) ≤ boxOuterMeasure 0 (Set.univ : Set (Fin 0 → ℝ)) := by
    rw [boxOuterMeasure_apply]
    refine le_iInf ?_
    intro t
    refine le_iInf ?_
    intro hcover
    have hxCover : (Fin.elim0 : Fin 0 → ℝ) ∈ ⋃ i, t i := by
      exact hcover (by simp)
    rcases Set.mem_iUnion.mp hxCover with ⟨i, hi⟩
    have htiNonempty : (t i).Nonempty := ⟨Fin.elim0, hi⟩
    have htiTop :
        boxOuterMeasureCoverCost 0 (t i) = (⊤ : ENNReal) :=
      boxOuterMeasureCoverCost_zeroDim_eq_top htiNonempty
    have htsumTop : (∑' n, boxOuterMeasureCoverCost 0 (t n)) = (⊤ : ENNReal) := by
      exact ENNReal.tsum_eq_top_of_eq_top ⟨i, htiTop⟩
    simpa [htsumTop]
  exact top_le_iff.mp hTopLe

/-- For a sequence of zero-dimensional open boxes, the sums of their outer measures
and their product volumes are both infinite. -/
private lemma tsum_boxOuterMeasure_toSet_zero
    (B : ℕ → OpenBox 0) :
    (∑' j, boxOuterMeasure 0 ((B j).toSet)) = ∑' j, ENNReal.ofReal ((B j).volume) := by
  have hLeft : (∑' j, boxOuterMeasure 0 ((B j).toSet)) = ⊤ := by
    apply ENNReal.tsum_eq_top_of_eq_top
    refine ⟨0, ?_⟩
    simpa [OpenBox.toSet] using boxOuterMeasure_zero_univ
  have hRight : (∑' j, ENNReal.ofReal ((B j).volume)) = ⊤ := by
    have hconst :
        (fun j : ℕ => ENNReal.ofReal ((B j).volume)) = fun _ : ℕ => (1 : ENNReal) := by
      funext j
      simp [OpenBox.volume]
    rw [hconst, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  exact hLeft.trans hRight.symm

/-- For a sequence of open coordinate boxes in any dimension, the sum of their outer
measures equals the sum of their product volumes. -/
lemma tsum_boxOuterMeasure_toSet
    {d : ℕ} (B : ℕ → OpenBox d) :
    (∑' j, boxOuterMeasure d ((B j).toSet)) = ∑' j, ENNReal.ofReal ((B j).volume) := by
  cases d with
  | zero =>
      exact tsum_boxOuterMeasure_toSet_zero (B := B)
  | succ d =>
      refine tsum_congr ?_
      intro j
      exact boxOuterMeasure_toSet (d := d) (B := B j)

/-- The outer measure of a set is bounded above by the infimum of total volumes
over sequences of open boxes covering it. -/
lemma boxOuterMeasure_le_rawInf
    {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    boxOuterMeasure d Ω ≤
      sInf
        {r : ENNReal |
          ∃ C : ℕ → OpenBox d,
            IsCoveredByBoxes Ω C ∧ r = ∑' j, ENNReal.ofReal ((C j).volume)} := by
  have hOfLe : boxOuterMeasure d Ω ≤ boxOuterMeasureCoverCost d Ω := by
    simpa [boxOuterMeasure] using
      (MeasureTheory.OuterMeasure.ofFunction_le
        (m := boxOuterMeasureCoverCost d)
        (m_empty := boxOuterMeasureCoverCost_empty d)
        (s := Ω))
  have hCostLe :
      boxOuterMeasureCoverCost d Ω ≤
        sInf
          {r : ENNReal |
            ∃ C : ℕ → OpenBox d,
              IsCoveredByBoxes Ω C ∧ r = ∑' j, ENNReal.ofReal ((C j).volume)} := by
    by_cases hΩ : Ω = ∅
    · simp [boxOuterMeasureCoverCost, hΩ]
    · simp [boxOuterMeasureCoverCost, hΩ]
  exact le_trans hOfLe hCostLe

/-- Every closed coordinate box in dimension zero has infinite outer measure under
sequence covers. -/
lemma boxOuterMeasure_zero_Icc (a b : Fin 0 → ℝ) :
    boxOuterMeasure 0 (Set.Icc a b) = (⊤ : ENNReal) := by
  have hset : (Set.Icc a b : Set (Fin 0 → ℝ)) = Set.univ := by
    ext x
    simp
  simpa [hset] using boxOuterMeasure_zero_univ

/-- In dimension zero, the outer measure of a closed coordinate box differs from its
product volume. -/
lemma boxOuterMeasure_zero_Icc_ne_volume (a b : Fin 0 → ℝ) :
    boxOuterMeasure 0 (Set.Icc a b) ≠ ENNReal.ofReal (∏ i : Fin 0, (b i - a i)) := by
  simpa [boxOuterMeasure_zero_Icc] using ENNReal.top_ne_one

/-- Equality of a closed coordinate box outer measure with its product volume forces
the dimension to be nonzero. -/
lemma boxOuterMeasure_Icc_eq_volume_imp_ne_zero
    {n : ℕ} {a b : Fin n → ℝ}
    (hEq : boxOuterMeasure n (Set.Icc a b) = ENNReal.ofReal (∏ i, (b i - a i))) :
    n ≠ 0 := by
  intro hn
  subst n
  exact boxOuterMeasure_zero_Icc_ne_volume a b hEq

/-- In positive dimension, the product volume of a closed coordinate box is bounded
above by the sum of the volumes of any sequence of open boxes covering it. -/
lemma closedBox_volume_le_coverSum
    {d : ℕ} (a b : Fin (d + 1) → ℝ) (h : ∀ i, a i ≤ b i)
    (C : ℕ → OpenBox (d + 1))
    (hcover : IsCoveredByBoxes (Set.Icc a b) C) :
    ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) ≤
      ∑' j, ENNReal.ofReal ((C j).volume) := by
  have hIccVolume :
      MeasureTheory.volume (Set.Icc a b) =
        ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) := by
    calc
      MeasureTheory.volume (Set.Icc a b)
          = ∏ i : Fin (d + 1), ENNReal.ofReal (b i - a i) := by
            simpa using (Real.volume_Icc_pi (a := a) (b := b))
      _ = ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) := by
            symm
            exact ENNReal.ofReal_prod_of_nonneg
              (s := Finset.univ)
              (f := fun i : Fin (d + 1) => b i - a i)
              (fun i _ => sub_nonneg.mpr (h i))
  have hmono :
      MeasureTheory.volume (Set.Icc a b) ≤
        MeasureTheory.volume (⋃ j, (C j).toSet) :=
    MeasureTheory.measure_mono hcover
  have hsub :
      MeasureTheory.volume (⋃ j, (C j).toSet) ≤
        ∑' j, MeasureTheory.volume ((C j).toSet) := by
    simpa using
      (MeasureTheory.measure_iUnion_le (μ := MeasureTheory.volume)
        (s := fun j => (C j).toSet))
  calc
    ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i))
        = MeasureTheory.volume (Set.Icc a b) := hIccVolume.symm
    _ ≤ MeasureTheory.volume (⋃ j, (C j).toSet) := hmono
    _ ≤ ∑' j, MeasureTheory.volume ((C j).toSet) := hsub
    _ = ∑' j, ENNReal.ofReal ((C j).volume) := by
          refine tsum_congr ?_
          intro j
          exact OpenBox.measure_toSet (B := C j)

/-- In positive dimension, the product volume of a closed coordinate box is bounded
above by its outer measure under sequence covers. -/
lemma closedBox_volume_le_boxOuterMeasure
    {d : ℕ} (a b : Fin (d + 1) → ℝ) (h : ∀ i, a i ≤ b i) :
    ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) ≤
      boxOuterMeasure (d + 1) (Set.Icc a b) := by
  have hIccVolume :
      MeasureTheory.volume (Set.Icc a b) =
        ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) := by
    calc
      MeasureTheory.volume (Set.Icc a b)
          = ∏ i : Fin (d + 1), ENNReal.ofReal (b i - a i) := by
            simpa using (Real.volume_Icc_pi (a := a) (b := b))
      _ = ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i)) := by
            symm
            exact ENNReal.ofReal_prod_of_nonneg
              (s := Finset.univ)
              (f := fun i : Fin (d + 1) => b i - a i)
              (fun i _ => sub_nonneg.mpr (h i))
  calc
    ENNReal.ofReal (∏ i : Fin (d + 1), (b i - a i))
        = MeasureTheory.volume (Set.Icc a b) := hIccVolume.symm
    _ ≤ boxOuterMeasure (d + 1) (Set.Icc a b) :=
      volume_le_boxOuterMeasure (d := d + 1) (Ω := Set.Icc a b)

/-- The outer-measure and volume bounds supplied by a sequence of open-box covers. -/
theorem boxOuterMeasure_cover_bounds
    (d : ℕ) (Ω : Set (Fin d → ℝ)) (B : ℕ → OpenBox d) :
    (IsCoveredByBoxes Ω B →
      boxOuterMeasure d Ω ≤ boxOuterMeasure d (⋃ j, (B j).toSet) ∧
        boxOuterMeasure d (⋃ j, (B j).toSet) ≤
          ∑' j, boxOuterMeasure d ((B j).toSet) ∧
          (∑' j, boxOuterMeasure d ((B j).toSet)) =
            ∑' j, ENNReal.ofReal ((B j).volume)) ∧
      boxOuterMeasure d Ω ≤
        sInf
          {r : ENNReal |
            ∃ C : ℕ → OpenBox d,
              IsCoveredByBoxes Ω C ∧
                r = ∑' j, ENNReal.ofReal ((C j).volume)} := by
  constructor
  · intro hcover
    refine ⟨?_, ?_, ?_⟩
    · exact (boxOuterMeasure d).mono hcover
    · simpa using
        (MeasureTheory.measure_iUnion_le (μ := boxOuterMeasure d)
          (s := fun j => (B j).toSet))
    · exact tsum_boxOuterMeasure_toSet (B := B)
  · exact boxOuterMeasure_le_rawInf (Ω := Ω)

/-- Basic range, monotonicity, finite-subadditivity, and countable-subadditivity
properties of an outer measure, together with a translation-invariance implication. -/
theorem outerMeasure_basic_properties
    (n : ℕ) (m : MeasureTheory.OuterMeasure (Fin n → ℝ)) :
    m ∅ = 0 ∧
      (∀ Ω : Set (Fin n → ℝ), 0 ≤ m Ω ∧ m Ω ≤ ⊤) ∧
      (∀ ⦃A B : Set (Fin n → ℝ)⦄, A ⊆ B → m A ≤ m B) ∧
      (∀ {J : Type*} (s : Finset J) (A : J → Set (Fin n → ℝ)),
        m (⋃ j ∈ s, A j) ≤ Finset.sum s (fun j => m (A j))) ∧
      (∀ {J : Type*} [Countable J] (A : J → Set (Fin n → ℝ)),
        m (⋃ j, A j) ≤ ∑' j, m (A j)) ∧
      ((∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
          m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω) →
        ∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
          m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω) := by
  constructor
  · exact m.empty
  constructor
  · intro Ω
    exact ⟨bot_le, le_top⟩
  constructor
  · intro A B hAB
    exact m.mono hAB
  constructor
  · intro J s A
    simpa using MeasureTheory.measure_biUnion_finset_le (μ := m) s A
  constructor
  · intro J _ A
    simpa using MeasureTheory.measure_iUnion_le (μ := m) (s := A)
  · intro h Ω x
    exact h Ω x
