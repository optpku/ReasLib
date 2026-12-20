/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import ReasLib.MeasureTheory.NullMeasurable

/-!
# Lebesgue measurability in Euclidean space

Lebesgue measurability is defined by the Carathéodory criterion for volume
outer measure. Open and closed sets, coordinate boxes, and sets of outer volume
zero satisfy the criterion. Translation preserves both measurability and
volume. In the plane, deleting the rational coordinate grid from the closed
unit square leaves a measurable set of volume one.
-/

namespace MeasureTheory.Lebesgue

/-- A subset of a finite-dimensional real Euclidean space is Lebesgue measurable when it is Carathéodory measurable for volume outer measure. -/
public def isLebesgueMeasurable (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (MeasureTheory.volume.toOuterMeasure).IsCaratheodory E

/-- The volume of a Lebesgue-measurable set, represented on the subtype of measurable sets. -/
public noncomputable def lebesgueMeasureOfSet (n : ℕ) :
    {E : Set (EuclideanSpace ℝ (Fin n)) // isLebesgueMeasurable n E} → ENNReal :=
  fun E => (MeasureTheory.volume.toOuterMeasure) E.1

/-- Every open subset of a finite-dimensional real Euclidean space is Carathéodory measurable for volume. -/
public theorem isCaratheodory_of_isOpen (n : ℕ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E) :
    isLebesgueMeasurable n E := by
  exact (MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume) E hE.measurableSet

/-- Open and closed subsets of a finite-dimensional real Euclidean space are Carathéodory measurable for volume. -/
public theorem isCaratheodory_of_isOpen_or_isClosed (n : ℕ) :
    (∀ E : Set (EuclideanSpace ℝ (Fin n)), IsOpen E → isLebesgueMeasurable n E) ∧
      (∀ E : Set (EuclideanSpace ℝ (Fin n)), IsClosed E → isLebesgueMeasurable n E) := by
  constructor
  · intro E hE
    exact isCaratheodory_of_isOpen n hE
  · intro E hE
    unfold isLebesgueMeasurable
    have h := MeasureTheory.OuterMeasure.isCaratheodory_compl
      (MeasureTheory.volume.toOuterMeasure)
      (isCaratheodory_of_isOpen n hE.isOpen_compl)
    simpa using h


/-- Every set of zero volume outer measure is Carathéodory measurable for volume. -/
public theorem isCaratheodory_of_outerMeasure_zero (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hE0 : (MeasureTheory.volume.toOuterMeasure) E = 0) :
    isLebesgueMeasurable n E := by
  unfold isLebesgueMeasurable
  exact MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero MeasureTheory.volume (by simpa using hE0)



/-- A subset of a null measurable set is measurable and null. -/
public theorem isCaratheodory_and_volume_eq_zero_of_subset_of_volume_eq_zero (n : ℕ)
    (A B : Set (EuclideanSpace ℝ (Fin n))) (hAB : A ⊆ B)
    (hBzero : MeasureTheory.volume B = 0) :
    isLebesgueMeasurable n A ∧ MeasureTheory.volume A = 0 := by
  have hAzero : MeasureTheory.volume A = 0 := MeasureTheory.measure_mono_null hAB hBzero
  exact ⟨isCaratheodory_of_outerMeasure_zero n A (by simpa using hAzero), hAzero⟩


/-- The preimage of an intersection with a translated set is the intersection of the preimage with
the original set. -/
private lemma preimage_add_inter_image (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (E t : Set (EuclideanSpace ℝ (Fin n))) :
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) =
        ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) ∩ E := by
  calc
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
        (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))
        = ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) ∩
          ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
            ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) := by
              rw [Set.preimage_inter]
    _ = ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) ∩ E := by
          rw [(Set.preimage_image_eq E (fun _ _ h => add_left_cancel h))]

/-- The preimage of a difference by a translated set is the difference of the preimage by the
original set. -/
private lemma preimage_add_diff_image (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (E t : Set (EuclideanSpace ℝ (Fin n))) :
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) =
        ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) \ E := by
  calc
    (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
        (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))
        = ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) \
          ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
            ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) := by
              rw [Set.preimage_sdiff]
    _ = ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) \ E := by
          rw [(Set.preimage_image_eq E (fun _ _ h => add_left_cancel h))]

/-- Translation in a real Euclidean space preserves Carathéodory measurability for volume and the
volume of the translated set. -/
public lemma isCaratheodory_image_add_and_volume
    (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (hE : (MeasureTheory.volume.toOuterMeasure).IsCaratheodory E) :
    (MeasureTheory.volume.toOuterMeasure).IsCaratheodory ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) ∧
      MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) =
        MeasureTheory.volume E := by
  constructor
  · intro t
    have hPreimageEq :
        MeasureTheory.volume t =
          MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) := by
      symm
      simpa using (MeasureTheory.measure_preimage_add MeasureTheory.volume x t)
    have hInterEq :
        MeasureTheory.volume (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) =
          MeasureTheory.volume
            (((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) ∩ E) := by
      calc
        MeasureTheory.volume (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))
            = MeasureTheory.volume
                ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
                  (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))) := by
                symm
                exact MeasureTheory.measure_preimage_add MeasureTheory.volume x
                  (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))
        _ = MeasureTheory.volume (((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) ∩ E) := by
              rw [preimage_add_inter_image n x E t]
    have hDiffEq :
        MeasureTheory.volume (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) =
          MeasureTheory.volume
            (((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) \ E) := by
      calc
        MeasureTheory.volume (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))
            = MeasureTheory.volume
                ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
                  (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))) := by
                symm
                exact MeasureTheory.measure_preimage_add MeasureTheory.volume x
                  (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))
        _ = MeasureTheory.volume (((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) \ E) := by
              rw [preimage_add_diff_image n x E t]
    calc
      MeasureTheory.volume t
          = MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) :=
            hPreimageEq
      _ = MeasureTheory.volume (((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) ∩ E) +
            MeasureTheory.volume (((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t) \ E) := by
              simpa [MeasureTheory.Measure.toOuterMeasure_apply] using
                hE ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹' t)
      _ = MeasureTheory.volume (t ∩ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) +
            MeasureTheory.volume (t \ ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) := by
              rw [← hInterEq, ← hDiffEq]
  · calc
      MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)
          = MeasureTheory.volume
              ((fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
                ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E)) := by
                symm
                exact MeasureTheory.measure_preimage_add MeasureTheory.volume x
                  (((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E))
      _ = MeasureTheory.volume E := by
            rw [(Set.preimage_image_eq E (fun _ _ h => add_left_cancel h))]

/-- Coordinate open boxes and coordinate closed boxes in a real Euclidean space are Carathéodory
measurable for volume. -/
public lemma isCaratheodory_coordinateBoxes (n : ℕ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    (MeasureTheory.volume.toOuterMeasure).IsCaratheodory {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i < x i ∧ x i < b i} ∧
      (MeasureTheory.volume.toOuterMeasure).IsCaratheodory
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i} := by
  have hOpenBox :
      IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i < x i ∧ x i < b i} := by
    have hBiInterOpen :
        IsOpen (⋂ i ∈ (Set.univ : Set (Fin n)),
          {x : EuclideanSpace ℝ (Fin n) | a i < x i ∧ x i < b i}) := by
      exact (Set.toFinite (Set.univ : Set (Fin n))).isOpen_biInter (fun i hi =>
        by
          simpa [Set.ofPred_and] using
            ((isOpen_lt continuous_const
              ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i))).inter
              (isOpen_lt
                ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i))
                continuous_const)))
    have hEq :
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i < x i ∧ x i < b i} =
          (⋂ i ∈ (Set.univ : Set (Fin n)),
            {x : EuclideanSpace ℝ (Fin n) | a i < x i ∧ x i < b i}) := by
      ext x
      simp
    rw [hEq]
    exact hBiInterOpen
  have hClosedBox :
      IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i} := by
    have hBiInterClosed :
        IsClosed (⋂ i ∈ (Set.univ : Set (Fin n)),
          {x : EuclideanSpace ℝ (Fin n) | a i ≤ x i ∧ x i ≤ b i}) := by
      exact isClosed_biInter (fun i hi =>
        by
          simpa [Set.ofPred_and] using
            ((isClosed_le continuous_const
              ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i))).inter
              (isClosed_le
                ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) i))
                continuous_const)))
    have hEq :
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i} =
          (⋂ i ∈ (Set.univ : Set (Fin n)),
            {x : EuclideanSpace ℝ (Fin n) | a i ≤ x i ∧ x i ≤ b i}) := by
      ext x
      simp
    rw [hEq]
    exact hBiInterClosed
  constructor
  · exact (MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume)
      _ hOpenBox.measurableSet
  · exact (MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume)
      _ hClosedBox.measurableSet

/-- The rational coordinate grid in the product of two real lines is countable and dense. -/
private lemma rationalFunctionSet_countable_dense :
    let Qfun : Set (Fin 2 → ℝ) :=
      Set.univ.pi (fun _ : Fin 2 => Set.range (fun q : ℚ => (q : ℝ)))
    Qfun.Countable ∧ Dense Qfun := by
  let Qfun : Set (Fin 2 → ℝ) :=
    Set.univ.pi (fun _ : Fin 2 => Set.range (fun q : ℚ => (q : ℝ)))
  have hQfunCountable : Qfun.Countable := by
    classical
    dsimp [Qfun]
    exact Set.countable_univ_pi (fun _ => Set.countable_range (fun q : ℚ => (q : ℝ)))
  have hDenseRangeRat : Dense (Set.range (fun q : ℚ => (q : ℝ))) := by
    simpa using! Rat.denseRange_cast
  have hQfunDense : Dense Qfun := by
    dsimp [Qfun]
    exact dense_pi Set.univ (fun _ _ => hDenseRangeRat)
  exact ⟨hQfunCountable, hQfunDense⟩

/-- The rational coordinate grid in the real Euclidean plane is countable, dense, null, and
Carathéodory measurable for volume. -/
private lemma rationalGrid_countable_dense_zero_isCaratheodory :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
    Q.Countable ∧ Dense Q ∧ MeasureTheory.volume Q = 0 ∧ (MeasureTheory.volume.toOuterMeasure).IsCaratheodory Q := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
    PiLp.homeomorph (p := (2 : ENNReal)) (β := fun _ : Fin 2 => ℝ)
  let Qfun : Set (Fin 2 → ℝ) :=
    Set.univ.pi (fun _ : Fin 2 => Set.range (fun q : ℚ => (q : ℝ)))
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
  have hQfun : Qfun.Countable ∧ Dense Qfun :=
    rationalFunctionSet_countable_dense
  have hQpreimage : Q = e ⁻¹' Qfun := by
    ext x
    constructor
    · intro hx i hi
      exact hx i
    · intro hx i
      exact hx i (by simp)
  have hQCountable : Q.Countable := by
    rw [hQpreimage]
    exact hQfun.1.preimage e.injective
  have hQDense : Dense Q := by
    rw [hQpreimage]
    exact Dense.preimage hQfun.2 e.isOpenMap
  have hQVolumeZero : MeasureTheory.volume Q = 0 :=
    Set.Countable.measure_zero hQCountable MeasureTheory.volume
  have hQMeas : (MeasureTheory.volume.toOuterMeasure).IsCaratheodory Q := by
    exact MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero MeasureTheory.volume hQVolumeZero
  exact ⟨hQCountable, hQDense, hQVolumeZero, hQMeas⟩

/-- The closed unit square in the real Euclidean plane is Carathéodory measurable for volume and has
volume one. -/
private lemma unitSquare_isCaratheodory_volume_one :
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}
    (MeasureTheory.volume.toOuterMeasure).IsCaratheodory U ∧ MeasureTheory.volume U = 1 := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}
  let eMeas : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hUClosed : IsClosed U := by
    have hUAsInter :
        U = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | x i ∈ Set.Icc (0 : ℝ) 1} := by
      ext x
      simp [U]
    rw [hUAsInter]
    refine isClosed_iInter ?_
    intro i
    exact isClosed_Icc.preimage ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i))
  have hUMeas : (MeasureTheory.volume.toOuterMeasure).IsCaratheodory U :=
    (MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume) U hUClosed.measurableSet
  have hUPreimage :
      U = eMeas ⁻¹' Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ)) := by
    ext x
    constructor
    · intro hx
      constructor
      · intro i
        exact (hx i).1
      · intro i
        exact (hx i).2
    · intro hx i
      exact ⟨hx.1 i, hx.2 i⟩
  have hVolumePreimage :
      MeasureTheory.volume U =
        MeasureTheory.volume (Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))) := by
    rw [hUPreimage]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage
      isClosed_Icc.nullMeasurableSet
  have hVolumeIcc :
      MeasureTheory.volume (Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))) = 1 := by
    simpa using (Real.volume_Icc_pi (a := fun _ : Fin 2 => (0 : ℝ)) (b := fun _ : Fin 2 => (1 : ℝ)))
  have hUVolumeOne : MeasureTheory.volume U = 1 := by
    calc
      MeasureTheory.volume U =
          MeasureTheory.volume (Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))) :=
        hVolumePreimage
      _ = 1 := hVolumeIcc
  exact ⟨hUMeas, hUVolumeOne⟩

/-- The closed unit square in the real Euclidean plane with its rational coordinate grid removed is
Carathéodory measurable, has volume one, and has empty interior. -/
public theorem unitSquare_diff_rationalPoints :
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | (∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1)} \
        {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
    (MeasureTheory.volume.toOuterMeasure).IsCaratheodory A ∧ MeasureTheory.volume A = 1 ∧ interior A = ∅ := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
  let A : Set (EuclideanSpace ℝ (Fin 2)) := U \ Q
  have hQ :
      Q.Countable ∧ Dense Q ∧ MeasureTheory.volume Q = 0 ∧ (MeasureTheory.volume.toOuterMeasure).IsCaratheodory Q := by
    simpa [Q] using rationalGrid_countable_dense_zero_isCaratheodory
  have hU : (MeasureTheory.volume.toOuterMeasure).IsCaratheodory U ∧ MeasureTheory.volume U = 1 := by
    simpa [U] using unitSquare_isCaratheodory_volume_one
  have hQComplMeas : (MeasureTheory.volume.toOuterMeasure).IsCaratheodory Qᶜ := MeasureTheory.OuterMeasure.isCaratheodory_compl _ hQ.2.2.2
  have hAAsInterMeas : (MeasureTheory.volume.toOuterMeasure).IsCaratheodory (U ∩ Qᶜ) :=
    (MeasureTheory.volume.toOuterMeasure).isCaratheodory_inter hU.1 hQComplMeas
  have hAAsInter : A = U ∩ Qᶜ := by
    ext x
    simp [A]
  have hAMeas : (MeasureTheory.volume.toOuterMeasure).IsCaratheodory A := by
    rw [hAAsInter]
    exact hAAsInterMeas
  have hInterVolumeZero : MeasureTheory.volume (U ∩ Q) = 0 :=
    MeasureTheory.measure_mono_null (by intro x hx; exact hx.2) hQ.2.2.1
  have hAVolume : MeasureTheory.volume A = 1 := by
    have hDiffVolume :
        MeasureTheory.volume (U \ Q) = MeasureTheory.volume U :=
      measure_sdiff_null' (μ := MeasureTheory.volume) (s₁ := U) (s₂ := Q)
        hInterVolumeZero
    calc
      MeasureTheory.volume A = MeasureTheory.volume (U \ Q) := by rfl
      _ = MeasureTheory.volume U := hDiffVolume
      _ = 1 := hU.2
  have hQSubsetACompl : Q ⊆ Aᶜ := by
    intro x hxQ hxA
    exact hxA.2 hxQ
  have hAInterior : interior A = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr (Dense.mono hQSubsetACompl hQ.2.1)
  exact ⟨hAMeas, hAVolume, hAInterior⟩

end MeasureTheory.Lebesgue
