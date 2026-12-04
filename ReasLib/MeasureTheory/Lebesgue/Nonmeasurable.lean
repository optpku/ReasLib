/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.MeasureTheory.Lebesgue
public import ReasLib.MeasureTheory.NullMeasurable
public import ReasLib.MeasureTheory.MeasurableSpace.Cardinality
public import ReasLib.MeasureTheory.OuterMeasure.TwoPiece
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Tactic.Linarith

/-!
# Nonmeasurable sets for Lebesgue outer measure

On the real line, Carathéodory measurability for Lebesgue outer measure agrees
with null measurability for Lebesgue measure. The module relates witnesses of
nonmeasurability to strict failures of the Carathéodory splitting identity.
It gives a subset of the closed unit interval with full outer measure and a
complement of positive outer measure, and derives failures of finite and
countable additivity on disjoint families.
-/

public section

open scoped BigOperators

/-- For Lebesgue outer measure on `ℝ`, failing Carathéodory
measurability is equivalent to failing null measurability for the associated measure. -/
lemma MeasureTheory.Lebesgue.not_isCaratheodory_iff_not_nullMeasurableSet
    {E : Set ℝ} :
    (¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) ↔
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  constructor
  · intro hCar hNull
    exact hCar
      (MeasureTheory.Measure.isCaratheodory_of_nullMeasurableSet
        (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) hNull)
  · intro hNull hCar
    exact hNull
      (MeasureTheory.Lebesgue.nullMeasurableSet_of_isCaratheodory hCar)

/-- A non-Carathéodory witness follows from any witness of
non-null-measurability for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_not_nullMeasurableSet
    (hExists :
      ∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  rcases hExists with ⟨E, hE⟩
  exact ⟨E, (MeasureTheory.Lebesgue.not_isCaratheodory_iff_not_nullMeasurableSet).2 hE⟩

/-- Any non-Carathéodory witness for Lebesgue outer measure yields a
non-null-measurable set for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_not_isCaratheodory
    (hExists :
      ∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases hExists with ⟨E, hE⟩
  exact ⟨E, (MeasureTheory.Lebesgue.not_isCaratheodory_iff_not_nullMeasurableSet).1 hE⟩

/-- Existence of a non-Carathéodory witness for Lebesgue outer
measure is equivalent to existence of a non-null-measurable witness for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_not_isCaratheodory_iff_exists_not_nullMeasurableSet
     :
    (∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) ↔
      (∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  constructor
  · exact MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_not_isCaratheodory
  · exact MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_not_nullMeasurableSet

/-- Any global non-null-measurable witness for Lebesgue measure can
be translated to one contained in `Set.Icc (0 : ℝ) 1`. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_not_nullMeasurableSet
    (hExists :
      ∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases hExists with ⟨E, hE⟩
  have hPieceExists :
      ∃ n : ℤ,
        ¬ MeasureTheory.NullMeasurableSet (E ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1))
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    have hCover : (⋃ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1)) = (Set.univ : Set ℝ) := by
      simpa using (iUnion_Icc_intCast ℝ)
    have hDecomp : E = ⋃ n : ℤ, E ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
      ext x
      constructor
      · intro hx
        have hxCover : x ∈ (⋃ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
          simpa [hCover] using (show x ∈ (Set.univ : Set ℝ) from trivial)
        rcases Set.mem_iUnion.mp hxCover with ⟨n, hn⟩
        exact Set.mem_iUnion.mpr ⟨n, ⟨hx, hn⟩⟩
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
        exact hn.1
    by_contra h
    have hAll : ∀ n : ℤ,
        MeasureTheory.NullMeasurableSet (E ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1))
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
      intro n
      by_contra hn
      exact h ⟨n, hn⟩
    have hE' : MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
      rw [hDecomp]
      exact MeasureTheory.NullMeasurableSet.iUnion hAll
    exact hE hE'
  rcases hPieceExists with ⟨n, hn⟩
  let A : Set ℝ :=
    (fun x : ℝ => x + (-(n : ℝ))) '' (E ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1))
  have hA_subset : A ⊆ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    constructor
    · have hxleft : (n : ℝ) ≤ x := hx.2.1
      linarith
    · have hxright : x ≤ (n : ℝ) + 1 := hx.2.2
      linarith
  have hA_not_nullMeasurable :
      ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    intro hA
    have hpre :
        MeasureTheory.NullMeasurableSet
          ((fun x : ℝ => x + (-(n : ℝ))) ⁻¹' A)
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
      hA.preimage
        (MeasureTheory.quasiMeasurePreserving_add_right
          (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (g := (-(n : ℝ))))
    have hpre_eq :
        ((fun x : ℝ => x + (-(n : ℝ))) ⁻¹' A) =
          E ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
      let f : ℝ → ℝ := fun x => x + (-(n : ℝ))
      have hf_inj : Function.Injective f := by
        intro x y hxy
        dsimp [f] at hxy
        linarith
      ext x
      constructor
      · intro hx
        rcases hx with ⟨y, hy, hyx⟩
        exact (hf_inj hyx) ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hPieceNull :
        MeasureTheory.NullMeasurableSet (E ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1))
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
      simpa [hpre_eq] using hpre
    exact hn hPieceNull
  exact ⟨A, hA_subset, hA_not_nullMeasurable⟩

/-- If Lebesgue measure on `ℝ` were complete, then any witness of
non-measurability would also be a witness of non-null-measurability. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_isComplete
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases MeasurableSpace.exists_notMeasurableSet_real with ⟨E, hE_not_measurable⟩
  refine ⟨E, ?_⟩
  intro hE_nullMeasurable
  exact hE_not_measurable hE_nullMeasurable.measurable_of_complete

/-- Under completeness of Lebesgue measure on `ℝ`, one gets a global
witness not almost-everywhere equal to any measurable set. -/
lemma MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_of_isComplete
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  exact
    MeasureTheory.exists_not_ae_eq_measurableSet_of_exists_not_measurableSet
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      MeasurableSpace.exists_notMeasurableSet_real

/-- A bounded witness on `Set.Icc (0 : ℝ) 1` that is not
almost-everywhere equal to any measurable set is, in particular, such a global witness on `ℝ`. -/
lemma MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_of_exists_Icc_witness
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  rcases hExists with ⟨E, _, hE⟩
  exact ⟨E, hE⟩

/-- Any global witness on `ℝ` that is not almost-everywhere equal to
any measurable set yields a bounded witness inside `Set.Icc (0 : ℝ) 1`. -/
lemma MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_measurableSet_of_exists_witness
    (hExists :
      ∃ E : Set ℝ,
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  have hExists_nonNull :
      ∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    (MeasureTheory.exists_not_nullMeasurableSet_of_exists_not_ae_eq_measurableSet (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
      hExists
  rcases
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_not_nullMeasurableSet
        hExists_nonNull with
    ⟨E, hE_subset, hE_nonNull⟩
  refine ⟨E, hE_subset, ?_⟩
  exact
    (MeasureTheory.not_ae_eq_measurableSet_of_not_nullMeasurableSet (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (E := E)) hE_nonNull

/-- Existence of a global witness not almost-everywhere equal to any
measurable set is equivalent to existence of such a witness already in `Set.Icc (0 : ℝ) 1`. -/
lemma MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_iff_exists_Icc_witness
     :
    (∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) := by
  constructor
  · exact
      MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_measurableSet_of_exists_witness
  · exact
      MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_of_exists_Icc_witness

/-- Bounded witness in `Set.Icc (0 : ℝ) 1` that is not
almost-everywhere equal to any measurable set for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_measurableSet_of_isComplete
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  exact
    MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_measurableSet_of_exists_witness
      MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_of_isComplete

/-- A strict split on the unit interval gives a subset of that interval that is not
null measurable for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_strict_split
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases hExists with ⟨E, hE_subset, hStrict⟩
  refine ⟨E, hE_subset, ?_⟩
  intro hE_null
  have hE_car :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E :=
    MeasureTheory.Measure.isCaratheodory_of_nullMeasurableSet
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) hE_null
  have hEq :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) =
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) ((Set.Icc (0 : ℝ) 1) ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) ((Set.Icc (0 : ℝ) 1) \ E) :=
    hE_car (Set.Icc (0 : ℝ) 1)
  have hLtSelf :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) := by
    simpa [hEq] using hStrict
  exact (lt_irrefl _ hLtSelf)

/-- Measurable-hull truncation of a set to `Set.Icc (0 : ℝ) 1`. -/
@[expose] def MeasureTheory.Lebesgue.IccMeasurableHull
    (A : Set ℝ) :
    Set ℝ := (MeasureTheory.toMeasurable (MeasureTheory.volume : MeasureTheory.Measure ℝ) A) ∩
    Set.Icc (0 : ℝ) 1

/-- Full-outer-measure candidate built from a set inside
`Set.Icc (0 : ℝ) 1`. -/
@[expose] def MeasureTheory.Lebesgue.IccFullOuterMeasureExtension
    (A : Set ℝ) :
    Set ℝ := A ∪ ((Set.Icc (0 : ℝ) 1) \ MeasureTheory.Lebesgue.IccMeasurableHull A)

/-- For `A ⊆ Set.Icc (0 : ℝ) 1`, the measurable-hull construction
stays in the interval, has full Lebesgue outer measure there, and has explicit interval
complement. -/
lemma MeasureTheory.Lebesgue.IccFullOuterMeasureExtension_properties
    {A : Set ℝ} (hA_subset_Icc : A ⊆ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Lebesgue.IccFullOuterMeasureExtension A ⊆ Set.Icc (0 : ℝ) 1 ∧
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          (MeasureTheory.Lebesgue.IccFullOuterMeasureExtension A) =
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
      (Set.Icc (0 : ℝ) 1 \ MeasureTheory.Lebesgue.IccFullOuterMeasureExtension A) =
        MeasureTheory.Lebesgue.IccMeasurableHull A \ A := by
  let μ : MeasureTheory.Measure ℝ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  let m : MeasureTheory.OuterMeasure ℝ := μ.toOuterMeasure
  let B : Set ℝ := MeasureTheory.Lebesgue.IccMeasurableHull A
  let E : Set ℝ := MeasureTheory.Lebesgue.IccFullOuterMeasureExtension A
  have hB_meas : MeasurableSet B := by
    dsimp [B, MeasureTheory.Lebesgue.IccMeasurableHull]
    exact (MeasureTheory.measurableSet_toMeasurable μ A).inter measurableSet_Icc
  have hA_subset_B : A ⊆ B := by
    intro x hxA
    dsimp [B, MeasureTheory.Lebesgue.IccMeasurableHull]
    exact ⟨MeasureTheory.subset_toMeasurable μ A hxA, hA_subset_Icc hxA⟩
  have hB_subset_Icc : B ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hxB
    exact hxB.2
  have hμB_eq_hμA : μ B = μ A := by
    dsimp [B, MeasureTheory.Lebesgue.IccMeasurableHull]
    calc
      μ ((MeasureTheory.toMeasurable μ A) ∩ Set.Icc (0 : ℝ) 1) =
          μ (A ∩ Set.Icc (0 : ℝ) 1) := by
            simpa using
              (MeasureTheory.Measure.measure_toMeasurable_inter_of_sFinite
                (μ := μ) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc A)
      _ = μ A := by
            congr
            ext x
            constructor
            · intro hx
              exact hx.1
            · intro hx
              exact ⟨hx, hA_subset_Icc hx⟩
  have hE_subset_Icc : E ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hxE
    rcases hxE with hxA | hxC
    · exact hA_subset_Icc hxA
    · exact hxC.1
  have hC_meas : MeasurableSet ((Set.Icc (0 : ℝ) 1) \ B) := by
    exact measurableSet_Icc.diff hB_meas
  have hC_car : m.IsCaratheodory ((Set.Icc (0 : ℝ) 1) \ B) :=
    MeasureTheory.Measure.isCaratheodory_of_nullMeasurableSet
      (μ := μ) hC_meas.nullMeasurableSet
  have hE_inter_C : E ∩ ((Set.Icc (0 : ℝ) 1) \ B) = ((Set.Icc (0 : ℝ) 1) \ B) := by
    ext x
    constructor
    · intro hx
      exact hx.2
    · intro hx
      exact ⟨Or.inr hx, hx⟩
  have hE_diff_C : E \ ((Set.Icc (0 : ℝ) 1) \ B) = A := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxE, hxNotC⟩
      rcases hxE with hxA | hxC
      · exact hxA
      · exact False.elim (hxNotC hxC)
    · intro hxA
      refine ⟨Or.inl hxA, ?_⟩
      intro hxC
      exact hxC.2 (hA_subset_B hxA)
  have hμB_add_hμC :
      μ B + μ ((Set.Icc (0 : ℝ) 1) \ B) = μ (Set.Icc (0 : ℝ) 1) := by
    have hIcc_inter_B : Set.Icc (0 : ℝ) 1 ∩ B = B := Set.inter_eq_right.2 hB_subset_Icc
    have hInterAddDiff :
        μ (Set.Icc (0 : ℝ) 1 ∩ B) + μ (Set.Icc (0 : ℝ) 1 \ B) = μ (Set.Icc (0 : ℝ) 1) :=
      MeasureTheory.measure_inter_add_diff (μ := μ) (s := Set.Icc (0 : ℝ) 1) hB_meas
    simpa [hIcc_inter_B] using hInterAddDiff
  have hE_full : m E = m (Set.Icc (0 : ℝ) 1) := by
    calc
      m E = m (E ∩ ((Set.Icc (0 : ℝ) 1) \ B)) + m (E \ ((Set.Icc (0 : ℝ) 1) \ B)) := hC_car E
      _ = m ((Set.Icc (0 : ℝ) 1) \ B) + m A := by
            simpa [hE_inter_C, hE_diff_C]
      _ = μ ((Set.Icc (0 : ℝ) 1) \ B) + μ A := by
            simp [m, MeasureTheory.Measure.toOuterMeasure_apply]
      _ = μ ((Set.Icc (0 : ℝ) 1) \ B) + μ B := by rw [hμB_eq_hμA]
      _ = μ (Set.Icc (0 : ℝ) 1) := by
            simpa [add_comm] using hμB_add_hμC
      _ = m (Set.Icc (0 : ℝ) 1) := by simp [m, MeasureTheory.Measure.toOuterMeasure_apply]
  have hComp_eq : (Set.Icc (0 : ℝ) 1) \ E = B \ A := by
    ext x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · have hxNotC : x ∉ ((Set.Icc (0 : ℝ) 1) \ B) := by
          intro hxC
          exact hx.2 (Or.inr hxC)
        by_contra hxNotB
        exact hxNotC ⟨hx.1, hxNotB⟩
      · intro hxA
        exact hx.2 (Or.inl hxA)
    · intro hx
      refine ⟨hB_subset_Icc hx.1, ?_⟩
      intro hxE
      rcases hxE with hxA | hxC
      · exact hx.2 hxA
      · exact hxC.2 hx.1
  refine ⟨hE_subset_Icc, ?_, ?_⟩
  · simpa [μ, m, E, MeasureTheory.Lebesgue.IccFullOuterMeasureExtension] using hE_full
  · simpa [B, E, MeasureTheory.Lebesgue.IccMeasurableHull,
      MeasureTheory.Lebesgue.IccFullOuterMeasureExtension] using hComp_eq

/-- If `A ⊆ Set.Icc (0 : ℝ) 1` is not null measurable for Lebesgue
measure, then the interval complement of the measurable-hull construction has positive outer
measure. -/
lemma MeasureTheory.Lebesgue.outerMeasure_compl_IccFullOuterMeasureExtension_pos
    {A : Set ℝ}
    (hA_subset_Icc : A ⊆ Set.Icc (0 : ℝ) 1)
    (hA_nonNull :
      ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    0 <
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
        ((Set.Icc (0 : ℝ) 1) \ MeasureTheory.Lebesgue.IccFullOuterMeasureExtension A) := by
  let μ : MeasureTheory.Measure ℝ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  let B : Set ℝ := MeasureTheory.Lebesgue.IccMeasurableHull A
  have hB_meas : MeasurableSet B := by
    dsimp [B, MeasureTheory.Lebesgue.IccMeasurableHull]
    exact (MeasureTheory.measurableSet_toMeasurable μ A).inter measurableSet_Icc
  have hA_subset_B : A ⊆ B := by
    intro x hxA
    dsimp [B, MeasureTheory.Lebesgue.IccMeasurableHull]
    exact ⟨MeasureTheory.subset_toMeasurable μ A hxA, hA_subset_Icc hxA⟩
  have hDiff_pos : 0 < μ (B \ A) := by
    have hDiff_ne_zero : μ (B \ A) ≠ 0 := by
      intro hZero
      have hAaeB : A =ᵐ[μ] B := by
        refine (MeasureTheory.ae_eq_set).2 ?_
        constructor
        · have hAB_empty : A \ B = ∅ := Set.diff_eq_empty.2 hA_subset_B
          simpa [hAB_empty]
        · simpa using hZero
      have hA_null : MeasureTheory.NullMeasurableSet A μ :=
        hB_meas.nullMeasurableSet.congr hAaeB.symm
      exact hA_nonNull (by simpa [μ] using hA_null)
    exact lt_of_le_of_ne zero_le (Ne.symm hDiff_ne_zero)
  have hComp_eq :
      (Set.Icc (0 : ℝ) 1 \ MeasureTheory.Lebesgue.IccFullOuterMeasureExtension A) = B \ A := by
    simpa [B] using
      (MeasureTheory.Lebesgue.IccFullOuterMeasureExtension_properties (A := A) hA_subset_Icc).2.2
  have hDiff_pos_outer :
      0 < ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (B \ A) := by
    simpa [μ, MeasureTheory.Measure.toOuterMeasure_apply] using hDiff_pos
  simpa [hComp_eq] using hDiff_pos_outer

/-- Any bounded non-null-measurable witness in `Set.Icc (0 : ℝ) 1`
yields a bounded witness with full outer measure and positive-complement outer measure. -/
lemma MeasureTheory.Lebesgue.exists_full_outerMeasure_Icc_of_exists_not_nullMeasurableSet_Icc
    (hExists :
      ∃ A : Set ℝ,
        A ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
        0 <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  rcases hExists with ⟨A, hA_subset_Icc, hA_nonNull⟩
  refine ⟨MeasureTheory.Lebesgue.IccFullOuterMeasureExtension A, ?_, ?_, ?_⟩
  · exact
      (MeasureTheory.Lebesgue.IccFullOuterMeasureExtension_properties
        (A := A) hA_subset_Icc).1
  · exact
      (MeasureTheory.Lebesgue.IccFullOuterMeasureExtension_properties
        (A := A) hA_subset_Icc).2.1
  · exact
      MeasureTheory.Lebesgue.outerMeasure_compl_IccFullOuterMeasureExtension_pos
        (A := A) hA_subset_Icc hA_nonNull

/-- Any bounded non-null-measurable witness in
`Set.Icc (0 : ℝ) 1` is in particular a global non-null-measurable witness. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_Icc_witness
    (hExists :
      ∃ A : Set ℝ,
        A ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases hExists with ⟨A, _, hA_nonNull⟩
  exact ⟨A, hA_nonNull⟩

/-- Bounded and global existence forms of non-null-measurable
witnesses for Lebesgue measure are equivalent. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_iff_exists_global
     :
    (∃ A : Set ℝ,
      A ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) ↔
      (∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  constructor
  · exact
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_Icc_witness
  · exact
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_not_nullMeasurableSet

/-- Bounded non-null-measurable witnesses in `Set.Icc (0 : ℝ) 1`
are equivalent to non-Carathéodory witnesses for Lebesgue outer measure on `ℝ`. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_iff_exists_not_isCaratheodory
     :
    (∃ A : Set ℝ,
      A ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ)) ↔
      (∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) := by
  constructor
  · intro hExistsIcc
    have hExistsGlobal :
        ∃ E : Set ℝ,
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_Icc_witness
        hExistsIcc
    exact
      MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_not_nullMeasurableSet
        hExistsGlobal
  · intro hExistsCar
    have hExistsGlobal :
        ∃ E : Set ℝ,
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_not_isCaratheodory hExistsCar
    exact
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_not_nullMeasurableSet
        hExistsGlobal

/-- If Lebesgue measure on `ℝ` is complete, then any non-measurable
subset witness yields a non-Carathéodory witness for Lebesgue outer measure. -/
lemma MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_not_measurableSet_of_isComplete
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)]
    (hExists : ∃ E : Set ℝ, ¬ MeasurableSet E) :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  have hExistsNonNull :
      ∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    rcases hExists with ⟨E, hE_not_measurable⟩
    refine ⟨E, ?_⟩
    intro hE_nullMeasurable
    exact hE_not_measurable hE_nullMeasurable.measurable_of_complete
  exact
    MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_not_nullMeasurableSet
      hExistsNonNull

/-- Under completeness of Lebesgue measure on `ℝ`, there exists a
non-Carathéodory witness for Lebesgue outer measure. -/
lemma MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_isComplete
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  exact
    MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_not_measurableSet_of_isComplete
      MeasurableSpace.exists_notMeasurableSet_real

/-- Non-Carathéodory witness for Lebesgue outer measure on
`ℝ`. -/
theorem MeasureTheory.Lebesgue.exists_not_isCaratheodory
     :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  rcases exists_nonNullMeasurableSet_volume_Icc_real with
    ⟨E, _hE_subset_Icc, hE_not_nullMeasurable⟩
  exact
    MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_not_nullMeasurableSet
      ⟨E, hE_not_nullMeasurable⟩

/-- Global non-null-measurable witness for Lebesgue
measure on `ℝ`, obtained from the bounded witness inside `Set.Icc (0 : ℝ) 1`. -/
theorem MeasureTheory.Lebesgue.exists_not_nullMeasurableSet
     :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  exact
    MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_Icc_witness
      exists_nonNullMeasurableSet_volume_Icc_real

/-- Any non-Carathéodory witness for Lebesgue outer measure yields a
bounded witness in `Set.Icc (0 : ℝ) 1` with full interval outer measure and positive complement
outer measure. -/
lemma MeasureTheory.Lebesgue.exists_full_outerMeasure_Icc_of_exists_not_isCaratheodory
    (hExists :
      ∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
        0 <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  have hExistsNonNullIcc :
      ∃ A : Set ℝ,
        A ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet A (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    (MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_iff_exists_not_isCaratheodory
      ).2 hExists
  exact
    MeasureTheory.Lebesgue.exists_full_outerMeasure_Icc_of_exists_not_nullMeasurableSet_Icc
      hExistsNonNullIcc

/-- There exists a subset of the unit interval with full Lebesgue outer measure and a complement of positive outer measure. -/
theorem MeasureTheory.Lebesgue.exists_full_outerMeasure_Icc
     :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
        0 <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  exact
    MeasureTheory.Lebesgue.exists_full_outerMeasure_Icc_of_exists_not_isCaratheodory
      MeasureTheory.Lebesgue.exists_not_isCaratheodory

/-- Any non-Carathéodory witness for Lebesgue outer measure yields a
fixed-interval strict-split witness on `Set.Icc (0 : ℝ) 1`. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_Icc_of_exists_not_isCaratheodory
    (hExists :
      ∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  rcases
      MeasureTheory.Lebesgue.exists_full_outerMeasure_Icc_of_exists_not_isCaratheodory
        hExists with
    ⟨E, hE_subset, hE_full, hComp_pos⟩
  refine ⟨E, hE_subset, ?_⟩
  have hIcc_ne_top :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    simpa [MeasureTheory.Measure.toOuterMeasure_apply, Real.volume_Icc]
  have hAdd0 :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) + 0 <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
    exact ENNReal.add_lt_add_left hIcc_ne_top hComp_pos
  simpa [Set.inter_eq_right.2 hE_subset, hE_full] using hAdd0

/-- Fixed-interval strict-split witness for
Lebesgue outer measure on `Set.Icc (0 : ℝ) 1`. -/
theorem MeasureTheory.Lebesgue.exists_strict_split_Icc
     :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  exact
    MeasureTheory.Lebesgue.exists_strict_split_Icc_of_exists_not_isCaratheodory
      MeasureTheory.Lebesgue.exists_not_isCaratheodory

/-- Any strict split at `T = Set.Icc (0 : ℝ) 1` forces the
interval complement term to have positive outer measure. -/
lemma MeasureTheory.Lebesgue.outerMeasure_Icc_diff_pos_of_strict_split
    {E : Set ℝ}
    (hStrict :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E)) :
    0 <
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
        ((Set.Icc (0 : ℝ) 1) \ E) := by
  by_contra hComp_nonpos
  have hComp_zero :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          ((Set.Icc (0 : ℝ) 1) \ E) = 0 := by
    exact le_antisymm (le_of_not_gt hComp_nonpos) zero_le
  have hInter_le :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          ((Set.Icc (0 : ℝ) 1) ∩ E) ≤
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          (Set.Icc (0 : ℝ) 1) := by
    exact
      MeasureTheory.measure_mono
        (Set.inter_subset_left : (Set.Icc (0 : ℝ) 1) ∩ E ⊆ Set.Icc (0 : ℝ) 1)
  have hRhs_le :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          ((Set.Icc (0 : ℝ) 1) ∩ E) +
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          ((Set.Icc (0 : ℝ) 1) \ E) ≤
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
        (Set.Icc (0 : ℝ) 1) := by
    calc
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          ((Set.Icc (0 : ℝ) 1) ∩ E) +
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
          ((Set.Icc (0 : ℝ) 1) \ E)
          =
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) + 0 := by
            simp [hComp_zero]
      _ ≤ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            (Set.Icc (0 : ℝ) 1) + 0 := by
            gcongr
      _ = ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            (Set.Icc (0 : ℝ) 1) := by
            simp
  exact (not_lt_of_ge hRhs_le) hStrict

/-- Any fixed-interval strict-split witness yields a bounded witness
with positive outer-measure complement inside `Set.Icc (0 : ℝ) 1`. -/
lemma MeasureTheory.Lebesgue.exists_positive_outerMeasure_complement_Icc_of_exists_strict_split
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        0 <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
  rcases hExists with ⟨E, hE_subset, hStrict⟩
  refine ⟨E, hE_subset, ?_⟩
  exact
    MeasureTheory.Lebesgue.outerMeasure_Icc_diff_pos_of_strict_split
      (E := E) hStrict

/-- Any fixed-interval strict-split witness on `Set.Icc (0 : ℝ) 1`
is, in particular, a global strict-split witness for Lebesgue outer measure. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_of_exists_Icc_split
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  rcases hExists with ⟨E, _, hStrict⟩
  refine ⟨E, Set.Icc (0 : ℝ) 1, ?_⟩
  simpa using hStrict

/-- For witnesses supported in `Set.Icc (0 : ℝ) 1`, the term
`((Set.Icc (0 : ℝ) 1) ∩ E)` simplifies to `E` in the strict-split inequality. -/
lemma MeasureTheory.Lebesgue.exists_Icc_split_iff_inter_simplified
     :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) := by
  constructor
  · intro hExists
    rcases hExists with ⟨E, hE_subset, hStrict⟩
    refine ⟨E, hE_subset, ?_⟩
    simpa [Set.inter_eq_right.2 hE_subset] using hStrict
  · intro hExists
    rcases hExists with ⟨E, hE_subset, hStrict⟩
    refine ⟨E, hE_subset, ?_⟩
    simpa [Set.inter_eq_right.2 hE_subset] using hStrict

/-- A subset `E ⊆ Set.Icc (0 : ℝ) 1` with full outer measure in
`Set.Icc (0 : ℝ) 1` and positive outer measure complement yields the fixed-interval strict-split
witness. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_Icc_of_exists_full_outerMeasure_Icc
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
          0 <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E) := by
  rcases hExists with ⟨E, hE_subset, hE_full, hComp_pos⟩
  refine ⟨E, hE_subset, ?_⟩
  have hIcc_ne_top :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    simpa [MeasureTheory.Measure.toOuterMeasure_apply, Real.volume_Icc]
  have hAdd0 :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) + 0 <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
            ((Set.Icc (0 : ℝ) 1) \ E) := by
    exact ENNReal.add_lt_add_left hIcc_ne_top hComp_pos
  simpa [Set.inter_eq_right.2 hE_subset, hE_full] using hAdd0

/-- A bounded full-outer-measure witness with positive interval
complement already gives a bounded non-null-measurable witness in `Set.Icc (0 : ℝ) 1`. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_full_outerMeasure_Icc
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
          0 <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  exact
    MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_strict_split
      (MeasureTheory.Lebesgue.exists_strict_split_Icc_of_exists_full_outerMeasure_Icc
        hExists)

/-- Any bounded non-null-measurable witness in
`Set.Icc (0 : ℝ) 1` yields a fixed-interval strict-split witness for Lebesgue outer measure. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_Icc_of_exists_not_nullMeasurableSet_Icc
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E) := by
  have hFull :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E =
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) ∧
          0 <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E) :=
    MeasureTheory.Lebesgue.exists_full_outerMeasure_Icc_of_exists_not_nullMeasurableSet_Icc
      hExists
  exact
    MeasureTheory.Lebesgue.exists_strict_split_Icc_of_exists_full_outerMeasure_Icc
      hFull

/-- On `Set.Icc (0 : ℝ) 1`, fixed-interval strict-split witnesses for
Lebesgue outer measure are equivalent to bounded non-null-measurable witnesses. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_Icc_iff_exists_not_nullMeasurableSet_Icc
     :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  constructor
  · exact
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_strict_split
  · exact
      MeasureTheory.Lebesgue.exists_strict_split_Icc_of_exists_not_nullMeasurableSet_Icc

/-- Fixed-interval strict-split witnesses on `Set.Icc (0 : ℝ) 1`
are equivalent to non-Carathéodory witnesses for Lebesgue outer measure on `ℝ`. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_Icc_iff_exists_not_isCaratheodory
     :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) ↔
      (∃ E : Set ℝ,
        ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) := by
  calc
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
              ((Set.Icc (0 : ℝ) 1) \ E)) ↔
        (∃ E : Set ℝ,
          E ⊆ Set.Icc (0 : ℝ) 1 ∧
            ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
      MeasureTheory.Lebesgue.exists_strict_split_Icc_iff_exists_not_nullMeasurableSet_Icc
    _ ↔
        (∃ E : Set ℝ,
          ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E) :=
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_iff_exists_not_isCaratheodory

/-- Any fixed-interval strict-split witness for Lebesgue outer
measure yields a bounded witness in `Set.Icc (0 : ℝ) 1` that is not almost-everywhere equal to any
measurable set. -/
lemma MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_measurableSet_of_exists_strict_split_Icc
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  rcases
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_strict_split
        hExists with ⟨E, hE_subset, hE_nonNull⟩
  refine ⟨E, hE_subset, ?_⟩
  exact
    (MeasureTheory.not_ae_eq_measurableSet_of_not_nullMeasurableSet (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (E := E)) hE_nonNull

/-- Any fixed-interval strict-split witness on
`Set.Icc (0 : ℝ) 1` yields a global non-null-measurable witness for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_strict_split_Icc
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (Set.Icc (0 : ℝ) 1) <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
                ((Set.Icc (0 : ℝ) 1) \ E)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_strict_split
        hExists with
    ⟨E, _, hE_nonNull⟩
  exact ⟨E, hE_nonNull⟩

/-- On the bounded interval `Set.Icc (0 : ℝ) 1`, existence of a
witness not almost-everywhere equal to any measurable set is equivalent to existence of a
non-null-measurable witness for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_iff_exists_not_nullMeasurableSet
     :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  constructor
  · intro hExists
    rcases hExists with ⟨E, hE_subset, hE_notAEEq⟩
    refine ⟨E, hE_subset, ?_⟩
    exact
      (MeasureTheory.not_nullMeasurableSet_of_not_ae_eq_measurableSet (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (E := E)) hE_notAEEq
  · intro hExists
    rcases hExists with ⟨E, hE_subset, hE_nonNull⟩
    refine ⟨E, hE_subset, ?_⟩
    exact
      (MeasureTheory.not_ae_eq_measurableSet_of_not_nullMeasurableSet (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (E := E)) hE_nonNull

/-- Any bounded witness in `Set.Icc (0 : ℝ) 1` that is not
almost-everywhere equal to a measurable set is a bounded non-null-measurable witness. -/
lemma MeasureTheory.Lebesgue.exists_Icc_not_nullMeasurableSet_of_exists_not_ae_eq
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  exact
    (MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_iff_exists_not_nullMeasurableSet
      ).1 hExists

/-- Any bounded non-null-measurable witness in `Set.Icc (0 : ℝ) 1`
upgrades to a bounded witness not almost-everywhere equal to any measurable set. -/
lemma MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_of_exists_not_nullMeasurableSet
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  exact
    (MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_iff_exists_not_nullMeasurableSet
      ).2 hExists

/-- A global witness not almost-everywhere equal to any measurable
set for Lebesgue measure is equivalent to a bounded non-null-measurable witness in
`Set.Icc (0 : ℝ) 1`. -/
lemma MeasureTheory.Lebesgue.exists_not_ae_eq_iff_exists_Icc_not_nullMeasurableSet
     :
    (∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  constructor
  · intro hExists
    rcases
        (MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_iff_exists_Icc_witness
          ).1 hExists with
      ⟨E, hE_subset, hE_notAEEq⟩
    exact
      (MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_iff_exists_not_nullMeasurableSet
        ).1 ⟨E, hE_subset, hE_notAEEq⟩
  · intro hExists
    rcases
        (MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_iff_exists_not_nullMeasurableSet
          ).2 hExists with
      ⟨E, hE_subset, hE_notAEEq⟩
    exact
      (MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_iff_exists_Icc_witness
        ).2 ⟨E, hE_subset, hE_notAEEq⟩

/-- A bounded witness in `Set.Icc (0 : ℝ) 1` that is not
almost-everywhere equal to any measurable set yields a bounded strict-split witness for Lebesgue
outer measure with the same split set. -/
lemma MeasureTheory.Lebesgue.exists_split_with_Icc_set_of_exists_Icc_not_ae_eq
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E T : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  rcases hExists with ⟨E, hE_subset, hE_notAEEq⟩
  have hE_nonNull := MeasureTheory.not_nullMeasurableSet_of_not_ae_eq_measurableSet
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) hE_notAEEq
  have hE_notCar := (MeasureTheory.Lebesgue.not_isCaratheodory_iff_not_nullMeasurableSet).2 hE_nonNull
  have hnot := (not_congr
    (((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).isCaratheodory_iff_le
      (s := E))).1 hE_notCar
  rcases not_forall.mp hnot with ⟨T, hT⟩
  exact ⟨E, T, hE_subset, lt_of_not_ge hT⟩

/-- Completeness of Lebesgue measure yields a bounded
non-null-measurable witness inside `Set.Icc (0 : ℝ) 1`. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_isComplete
    [((MeasureTheory.volume : MeasureTheory.Measure ℝ).IsComplete)] :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  exact
    MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_Icc_of_exists_not_nullMeasurableSet
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_isComplete

/-- Bounded witness in `Set.Icc (0 : ℝ) 1` that is not
almost-everywhere equal to any measurable set for Lebesgue measure. -/
theorem MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_measurableSet
     :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  exact
    MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_measurableSet_of_exists_strict_split_Icc
      MeasureTheory.Lebesgue.exists_strict_split_Icc

/-- Any bounded non-null-measurable witness in `Set.Icc (0 : ℝ) 1`
yields a non-Carathéodory witness for Lebesgue outer measure. -/
lemma MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_Icc_not_nullMeasurableSet
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  rcases hExists with ⟨E, _, hE_nonNull⟩
  exact
    ⟨E,
      (MeasureTheory.Lebesgue.not_isCaratheodory_iff_not_nullMeasurableSet (E := E)).2 hE_nonNull⟩

/-- Any bounded witness in `Set.Icc (0 : ℝ) 1` that is not
almost-everywhere equal to a measurable set yields a non-null-measurable subset of `ℝ`
for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_Icc_not_ae_eq
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases
      (MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_iff_exists_not_nullMeasurableSet
        ).1 hExists with
    ⟨E, _, hE_nonNull⟩
  exact ⟨E, hE_nonNull⟩

/-- Any non-null-measurable witness yields a strict-split witness for
Lebesgue outer measure. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_of_exists_not_nullMeasurableSet
    (hExists :
      ∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  rcases
      MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_not_nullMeasurableSet hExists
    with
    ⟨E, hE⟩
  have hnot :
      ¬ ∀ t : Set ℝ,
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (t ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (t \ E) ≤
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) t := by
    exact
      (not_congr
        (((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).isCaratheodory_iff_le
          (s := E))).1 hE
  rcases not_forall.mp hnot with ⟨T, hT⟩
  exact ⟨E, T, lt_of_not_ge hT⟩

/-- Any strict-split witness for Lebesgue outer measure yields a
non-null-measurable subset of `ℝ`. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_strict_split
    (hExists :
      ∃ E T : Set ℝ,
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases hExists with ⟨E, T, hStrict⟩
  have hNotCar :
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
    intro hCar
    have hle :
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) ≤
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T := by
      exact
        (((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure.isCaratheodory_iff_le
          (s := E)).1 hCar) T
    exact (not_le_of_gt hStrict) hle
  exact ⟨E, (MeasureTheory.Lebesgue.not_isCaratheodory_iff_not_nullMeasurableSet).1 hNotCar⟩

/-- Strict-split witness for Lebesgue outer measure on
`ℝ`. -/
lemma MeasureTheory.Lebesgue.exists_strict_split
     :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  exact
    MeasureTheory.Lebesgue.exists_strict_split_of_exists_Icc_split
      MeasureTheory.Lebesgue.exists_strict_split_Icc

/-- Any bounded witness in `Set.Icc (0 : ℝ) 1` that is not
almost-everywhere equal to any measurable set yields a non-Carathéodory witness for Lebesgue outer
measure. -/
lemma MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_Icc_not_ae_eq
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E : Set ℝ,
      ¬ ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure).IsCaratheodory E := by
  have hExistsNonNull :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    MeasureTheory.Lebesgue.exists_Icc_not_nullMeasurableSet_of_exists_not_ae_eq
      hExists
  exact
    MeasureTheory.Lebesgue.exists_not_isCaratheodory_of_exists_Icc_not_nullMeasurableSet
      hExistsNonNull

/-- Any strict split witness for Lebesgue outer measure gives a
non-null-measurable subset of `ℝ`. -/
lemma MeasureTheory.Lebesgue.not_nullMeasurableSet_of_strict_split
    {E T : Set ℝ}
    (hStrict :
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  apply (MeasureTheory.Lebesgue.not_isCaratheodory_iff_not_nullMeasurableSet).1
  intro hE
  exact (ne_of_lt hStrict) (hE T)

/-- A bounded strict-split witness on `Set.Icc (0 : ℝ) 1` already
produces a non-null-measurable subset of `ℝ` for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_split_in_Icc
    (hExists :
      ∃ E T : Set ℝ,
        T ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ∃ E : Set ℝ,
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rcases hExists with ⟨E, T, _, hStrict⟩
  exact ⟨E,
    MeasureTheory.Lebesgue.not_nullMeasurableSet_of_strict_split
      (E := E) (T := T) hStrict⟩

/-- For Lebesgue outer measure on `ℝ`, strict-split witnesses exist
if and only if non-null-measurable sets exist for Lebesgue measure. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_iff_exists_not_nullMeasurableSet
     :
    (∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) ↔
      (∃ E : Set ℝ,
        ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := by
  constructor
  · exact
      MeasureTheory.Lebesgue.exists_not_nullMeasurableSet_of_exists_strict_split
  · exact
      MeasureTheory.Lebesgue.exists_strict_split_of_exists_not_nullMeasurableSet

/-- Any bounded witness in `Set.Icc (0 : ℝ) 1` that is not
almost-everywhere equal to a measurable set yields a strict-split witness for Lebesgue outer
measure. -/
lemma MeasureTheory.Lebesgue.exists_strict_split_of_exists_Icc_not_ae_eq
    (hExists :
      ∃ E : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ∀ t : Set ℝ, MeasurableSet t →
            ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) :
    ∃ E T : Set ℝ,
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E) := by
  exact MeasureTheory.Lebesgue.exists_strict_split_of_exists_not_nullMeasurableSet
    (MeasureTheory.exists_not_nullMeasurableSet_of_exists_not_ae_eq_measurableSet
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_of_exists_Icc_witness hExists))

/-- A bounded strict-split witness whose split set lies in
`Set.Icc (0 : ℝ) 1` yields a bounded witness not almost-everywhere equal to any measurable set. -/
lemma MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_of_exists_split_with_Icc_set
    (hExists :
      ∃ E T : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) :
    ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) := by
  rcases hExists with ⟨E, T, hE_subset, hStrict⟩
  have hE_nonNull :
      ¬ MeasureTheory.NullMeasurableSet E (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    MeasureTheory.Lebesgue.not_nullMeasurableSet_of_strict_split
      (E := E) (T := T) hStrict
  exact
    ⟨E, hE_subset,
      (MeasureTheory.not_ae_eq_measurableSet_of_not_nullMeasurableSet (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (E := E)) hE_nonNull⟩

/-- Bounded not-a.e.-equal witnesses in `Set.Icc (0 : ℝ) 1` are
equivalent to bounded strict-split witnesses for Lebesgue outer measure with split set in the same
interval. -/
lemma MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_iff_exists_split_with_Icc_set
     :
    (∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧
        ∀ t : Set ℝ, MeasurableSet t →
          ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t)) ↔
      (∃ E T : Set ℝ,
        E ⊆ Set.Icc (0 : ℝ) 1 ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) T <
            ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T ∩ E) +
              ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (T \ E)) := by
  constructor
  · exact
      MeasureTheory.Lebesgue.exists_split_with_Icc_set_of_exists_Icc_not_ae_eq
  · exact
      MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_of_exists_split_with_Icc_set

/-- There exists a subset of `ℝ` that is not almost-everywhere equal to any
measurable set for Lebesgue measure. -/
theorem MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet :
    ∃ E : Set ℝ,
      ∀ t : Set ℝ, MeasurableSet t →
        ¬ (E =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure ℝ)] t) :=
  MeasureTheory.Lebesgue.exists_not_ae_eq_measurableSet_of_exists_Icc_witness
    MeasureTheory.Lebesgue.exists_Icc_not_ae_eq_measurableSet

/-- Lebesgue outer measure on `ℝ` fails countable additivity on some
pairwise disjoint sequence of subsets. -/
theorem MeasureTheory.Lebesgue.exists_disjoint_family_ne_tsum :
    ∃ A : ℕ → Set ℝ,
      Pairwise (fun i j : ℕ => Disjoint (A i) (A j)) ∧
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (⋃ j : ℕ, A j) ≠
          ∑' j : ℕ, ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (A j) :=
  MeasureTheory.OuterMeasure.exists_disjoint_family_of_exists_strict_split
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure)
    MeasureTheory.Lebesgue.exists_strict_split

/-- Lebesgue outer measure on `ℝ` fails finite additivity on some
pairwise disjoint finite family of subsets. -/
theorem MeasureTheory.Lebesgue.exists_disjoint_fin_family_ne_sum :
    ∃ n : ℕ,
      ∃ A : Fin n → Set ℝ,
        Pairwise (fun i j : Fin n => Disjoint (A i) (A j)) ∧
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (⋃ j : Fin n, A j) ≠
            ∑ j : Fin n, ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) (A j) := by
  obtain ⟨E, T, hStrict⟩ := MeasureTheory.Lebesgue.exists_strict_split
  exact ⟨2, Set.twoPieceFamilyFin E T, Set.pairwiseDisjoint_twoPieceFamilyFin E T,
    MeasureTheory.OuterMeasure.iUnion_twoPieceFamilyFin_ne_sum
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).toOuterMeasure) E T hStrict⟩
