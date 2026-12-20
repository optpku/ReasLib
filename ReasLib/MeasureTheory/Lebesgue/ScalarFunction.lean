/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.MeasurableFunction
import all ReasLib.MeasureTheory.MeasurableFunction
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

/-!
# Scalar Lebesgue measurable functions on Euclidean subsets

Coordinate characterizations, the zero-dimensional domain condition, and closure under
continuous scalar operations for functions on null-measurable Euclidean subsets.
-/

public section

/-- A real-valued function on a null-measurable Euclidean subset is Lebesgue measurable when
every open preimage has a null-measurable ambient representative. -/
@[expose] def IsLebesgueMeasurableScalarFunction (n : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (g : Ω → ℝ) : Prop :=
  MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
    ∀ V : Set ℝ, IsOpen V →
      ∃ E : Set (EuclideanSpace ℝ (Fin n)),
        MeasureTheory.NullMeasurableSet E
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
          Subtype.val '' (g ⁻¹' V) = Ω ∩ E

/-- On a Lebesgue measurable Euclidean subset `Ω`, a real-valued function `f` is
Lebesgue measurable exactly when every strict superlevel set `{x ∈ Ω | a < f x}`,
viewed in the ambient Euclidean space via `Subtype.val`, is null-measurable. -/
theorem IsLebesgueMeasurableScalarFunction.iff_preimage_Ioi_nullMeasurable
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : Ω → ℝ} :
    MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) →
      (IsLebesgueMeasurableScalarFunction n Ω f ↔
        ∀ a : ℝ,
          MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' Set.Ioi a))
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  intro hΩ
  constructor
  · intro hf a
    obtain ⟨E, hE, hEq⟩ := hf.2 (Set.Ioi a) isOpen_Ioi
    exact hEq.symm ▸ hf.1.inter hE
  · intro hIoi
    refine ⟨hΩ, ?_⟩
    intro V hV
    have hVGen : @MeasurableSet ℝ (MeasurableSpace.generateFrom (Set.range Set.Ioi)) V := by
      rw [← borel_eq_generateFrom_Ioi, ← BorelSpace.measurable_eq]
      exact hV.measurableSet
    have hPre := MeasureTheory.nullMeasurableSet_subtype_image_preimage_of_generateFrom
      MeasureTheory.volume (f := f) (C := Set.range Set.Ioi) hΩ
      (fun _ ⟨a, ha⟩ => ha ▸ hIoi a) hVGen
    have hSubset : Subtype.val '' (f ⁻¹' V) ⊆ Ω := by
      simpa only [Subtype.range_val] using Set.image_subset_range Subtype.val (f ⁻¹' V)
    exact ⟨Subtype.val '' (f ⁻¹' V), hPre, (Set.inter_eq_right.mpr hSubset).symm⟩

/-- Every coordinate of a Lebesgue measurable vector map is
Lebesgue measurable as a scalar map. -/
lemma IsLebesgueMeasurableFunction.coordinates
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hf : IsLebesgueMeasurableFunction n m Ω f) :
    ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  intro j
  refine ⟨hf.1, ?_⟩
  intro V hV
  let W : Set (EuclideanSpace ℝ (Fin m)) := {x | x j ∈ V}
  have hWOpen : IsOpen W := by
    simpa [W, Set.preimage] using hV.preimage (EuclideanSpace.proj j).continuous
  rcases hf.2 W hWOpen with ⟨E, hENull, hEq⟩
  refine ⟨E, hENull, ?_⟩
  simpa [W, Set.preimage] using hEq

/-- In positive codimension, coordinate measurability implies
`Ω` is null measurable. -/
private lemma IsLebesgueMeasurableFunction.domain_nullMeasurable_of_coordinates
    {n m : ℕ} (hm : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hcoord : ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  exact (hcoord ⟨0, hm⟩).1

/-- Preimages of open coordinate boxes are intersections of
coordinate interval preimages. -/
private lemma IsLebesgueMeasurableFunction.preimage_openBox_eq_iInter
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (a b : Fin m → ℝ) :
    Subtype.val '' (f ⁻¹' {x : EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, a i < x i ∧ x i < b i}) =
      Ω ∩ Set.iInter (fun i : Fin m =>
        Subtype.val '' ((fun x => f x i) ⁻¹' Set.Ioo (a i) (b i))) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨xΩ, hxBox, rfl⟩
    refine ⟨xΩ.2, ?_⟩
    refine (Set.mem_iInter).2 ?_
    intro i
    have hxIoo : f xΩ i ∈ Set.Ioo (a i) (b i) := by
      simpa [Set.mem_Ioo] using hxBox i
    exact ⟨xΩ, hxIoo, rfl⟩
  · intro hx
    rcases hx with ⟨hxΩ, hxCoord⟩
    have hxCoord' :
        ∀ i : Fin m,
          x ∈ Subtype.val '' ((fun x => f x i) ⁻¹' Set.Ioo (a i) (b i)) := by
      exact (Set.mem_iInter).1 hxCoord
    let xΩ : Ω := ⟨x, hxΩ⟩
    refine ⟨xΩ, ?_, rfl⟩
    intro i
    rcases hxCoord' i with ⟨y, hyIoo, hyEq⟩
    have hySubtype : y = xΩ := Subtype.ext hyEq
    have hyIneq : a i < f xΩ i ∧ f xΩ i < b i := by
      simpa [Set.mem_Ioo, hySubtype] using hyIoo
    exact hyIneq

/-- For `m > 0`, coordinatewise scalar measurability implies
vector-valued measurability. -/
lemma IsLebesgueMeasurableFunction.of_coordinates
    {n m : ℕ} (hm : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hcoord : ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    IsLebesgueMeasurableFunction n m Ω f := by
  have hΩ :
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
    IsLebesgueMeasurableFunction.domain_nullMeasurable_of_coordinates hm hcoord
  have hbox :
      ∀ a b : Fin m → ℝ,
        MeasureTheory.NullMeasurableSet
          (Subtype.val '' (f ⁻¹' {x : EuclideanSpace ℝ (Fin m) |
            ∀ i : Fin m, a i < x i ∧ x i < b i}))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
    intro a b
    choose E hENull hEEq using
      (fun i : Fin m => (hcoord i).2 (Set.Ioo (a i) (b i)) isOpen_Ioo)
    have hCoordEq :
        Ω ∩ Set.iInter (fun i : Fin m =>
          Subtype.val '' ((fun x => f x i) ⁻¹' Set.Ioo (a i) (b i))) =
          Ω ∩ Set.iInter (fun i : Fin m => E i) := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨hxΩ, hxCoord⟩
        refine ⟨hxΩ, ?_⟩
        refine (Set.mem_iInter).2 ?_
        intro i
        have hxCoord' :
            x ∈ Subtype.val '' ((fun x => f x i) ⁻¹' Set.Ioo (a i) (b i)) :=
          (Set.mem_iInter).1 hxCoord i
        have hxInΩEi : x ∈ Ω ∩ E i := (hEEq i) ▸ hxCoord'
        exact hxInΩEi.2
      · intro hx
        rcases hx with ⟨hxΩ, hxCoord⟩
        refine ⟨hxΩ, ?_⟩
        refine (Set.mem_iInter).2 ?_
        intro i
        have hxCoord' : x ∈ E i := (Set.mem_iInter).1 hxCoord i
        have hxInΩEi : x ∈ Ω ∩ E i := ⟨hxΩ, hxCoord'⟩
        exact (hEEq i).symm ▸ hxInΩEi
    have hInterE :
        MeasureTheory.NullMeasurableSet (Set.iInter (fun i : Fin m => E i))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
      MeasureTheory.NullMeasurableSet.iInter hENull
    have hInter :
        MeasureTheory.NullMeasurableSet (Ω ∩ Set.iInter (fun i : Fin m => E i))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
      hΩ.inter hInterE
    have hBoxEq :
        Subtype.val '' (f ⁻¹' {x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, a i < x i ∧ x i < b i}) =
          Ω ∩ Set.iInter (fun i : Fin m => E i) :=
      (IsLebesgueMeasurableFunction.preimage_openBox_eq_iInter
        (f := f) a b).trans hCoordEq
    exact hBoxEq ▸ hInter
  exact
    (isLebesgueMeasurableFunction_iff_preimage_openBox_nullMeasurable (Ω := Ω) (f := f) hΩ).2
      hbox

/-- For positive target dimension, vector measurability is
equivalent to coordinatewise scalar measurability. -/
private theorem IsLebesgueMeasurableFunction.coordinates_iff_of_pos
    {n m : ℕ} (hm : 0 < m) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} :
    IsLebesgueMeasurableFunction n m Ω f ↔
      ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  constructor
  · intro hf
    exact IsLebesgueMeasurableFunction.coordinates hf
  · intro hcoord
    exact IsLebesgueMeasurableFunction.of_coordinates hm hcoord

/-- Adding explicit domain null measurability yields the
coordinatewise characterization in all target dimensions, including `m = 0`. -/
theorem IsLebesgueMeasurableFunction.iff_domain_and_coordinates
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} :
    IsLebesgueMeasurableFunction n m Ω f ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
      ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  constructor
  · intro hf
    exact ⟨hf.1, IsLebesgueMeasurableFunction.coordinates hf⟩
  · intro h
    rcases h with ⟨hΩ, hcoord⟩
    by_cases hm : 0 < m
    · exact IsLebesgueMeasurableFunction.of_coordinates hm hcoord
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0
      refine ⟨hΩ, ?_⟩
      intro V _hV
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ V
      · refine ⟨Ω, hΩ, ?_⟩
        have hpreimage_univ : f ⁻¹' V = Set.univ := by
          ext x
          constructor
          · intro _hx
            trivial
          · intro _hx
            have hfx : f x = (0 : EuclideanSpace ℝ (Fin 0)) := by
              ext i
              exact Fin.elim0 i
            simpa [hfx] using h0
        have himage_univ : Subtype.val '' (f ⁻¹' V) = Ω := by
          rw [hpreimage_univ]
          ext x
          constructor
          · rintro ⟨xΩ, -, rfl⟩
            exact xΩ.2
          · intro hxΩ
            exact ⟨⟨x, hxΩ⟩, trivial, rfl⟩
        calc
          Subtype.val '' (f ⁻¹' V) = Ω := himage_univ
          _ = Ω ∩ Ω := by simp
      · refine ⟨∅, MeasurableSet.empty.nullMeasurableSet, ?_⟩
        have hpreimage_empty : f ⁻¹' V = ∅ := by
          ext x
          constructor
          · intro hxV
            have hfx : f x = (0 : EuclideanSpace ℝ (Fin 0)) := by
              ext i
              exact Fin.elim0 i
            have hzero : (0 : EuclideanSpace ℝ (Fin 0)) ∈ V := by
              simpa [hfx] using hxV
            exact (h0 hzero).elim
          · intro hxEmpty
            exact False.elim (Set.notMem_empty x hxEmpty)
        calc
          Subtype.val '' (f ⁻¹' V) = ∅ := by
            rw [hpreimage_empty]
            simp
          _ = Ω ∩ ∅ := by simp

/-- If either `m > 0` or `Ω` is null measurable, then
vector-valued measurability is equivalent to coordinatewise scalar
measurability. -/
theorem IsLebesgueMeasurableFunction.iff_coordinates_of_pos_or_nullMeasurableSet
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} :
    ((0 < m) ∨
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) →
      (IsLebesgueMeasurableFunction n m Ω f ↔
        ∀ j : Fin m, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) := by
  intro h
  rcases h with hm | hΩ
  · exact IsLebesgueMeasurableFunction.coordinates_iff_of_pos hm
  · constructor
    · intro hf
      exact IsLebesgueMeasurableFunction.coordinates hf
    · intro hcoord
      exact
        (IsLebesgueMeasurableFunction.iff_domain_and_coordinates
          (n := n) (m := m) (Ω := Ω) (f := f)).2 ⟨hΩ, hcoord⟩

/-- When the codomain has dimension `0`, vector-valued
Lebesgue measurability is equivalent to null measurability of the domain. -/
lemma IsLebesgueMeasurableFunction.iff_nullMeasurableSet_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    IsLebesgueMeasurableFunction n 0 Ω f ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  simpa using
    (IsLebesgueMeasurableFunction.iff_domain_and_coordinates
      (n := n) (m := 0) (Ω := Ω) (f := f))

/-- When the codomain is `ℝ^0`, the coordinatewise scalar
measurability condition is always satisfied. -/
lemma IsLebesgueMeasurableFunction.coordinates_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  intro j
  exact Fin.elim0 j

/-- In codimension `0`, the coordinatewise measurability
witness is unique because `Fin 0` is empty. -/
private lemma IsLebesgueMeasurableFunction.coordinates_zero_proof_unique
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord1 hcoord2 :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    hcoord1 = hcoord2 := by
  funext j
  exact Fin.elim0 j

/-- When the codomain is `ℝ^0`, the coordinatewise scalar
measurability condition is equivalent to `True`. -/
private lemma IsLebesgueMeasurableFunction.coordinates_zero_iff_true
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ↔ True := by
  constructor
  · intro _hcoord
    trivial
  · intro _hTrue
    exact IsLebesgueMeasurableFunction.coordinates_zero
      (n := n) (Ω := Ω) (f := f)

/-- For maps into `ℝ^0`, the coordinate characterization is equivalent to vector
Lebesgue measurability, since the coordinate condition is vacuous. -/
private lemma IsLebesgueMeasurableFunction.coordinates_iff_zero_iff
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ↔
      IsLebesgueMeasurableFunction n 0 Ω f := by
  constructor
  · intro hIff
    exact hIff.2
      (IsLebesgueMeasurableFunction.coordinates_zero
        (n := n) (Ω := Ω) (f := f))
  · intro hf
    constructor
    · intro _hfMeas
      exact IsLebesgueMeasurableFunction.coordinates_zero
        (n := n) (Ω := Ω) (f := f)
    · intro _hcoord
      exact hf

/-- For maps into `ℝ^0`, the implication from coordinate measurability to vector
measurability is equivalent to the implication from `True` to domain null measurability. -/
private lemma IsLebesgueMeasurableFunction.reverse_coordinates_zero_iff_true_imp
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f) ↔
      (True →
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  constructor
  · intro h
    intro hTrue
    have hcoord :
        ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) :=
      (IsLebesgueMeasurableFunction.coordinates_zero_iff_true
        (n := n) (Ω := Ω) (f := f)).2 hTrue
    have hf : IsLebesgueMeasurableFunction n 0 Ω f := h hcoord
    exact (IsLebesgueMeasurableFunction.iff_nullMeasurableSet_zero
      (n := n) (Ω := Ω) (f := f)).1 hf
  · intro h
    intro hcoord
    have hTrue : True :=
      (IsLebesgueMeasurableFunction.coordinates_zero_iff_true
        (n := n) (Ω := Ω) (f := f)).1 hcoord
    have hΩ :
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
      h hTrue
    exact (IsLebesgueMeasurableFunction.iff_nullMeasurableSet_zero
      (n := n) (Ω := Ω) (f := f)).2 hΩ

/-- In codimension `0`, domain null measurability is
sufficient to obtain the reverse coordinate implication. -/
private lemma IsLebesgueMeasurableFunction.of_coordinates_zero_of_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f := by
  intro _hcoord
  exact (IsLebesgueMeasurableFunction.iff_nullMeasurableSet_zero
    (n := n) (Ω := Ω) (f := f)).2 hΩ

/-- In codimension `0`, any proof of the reverse coordinate
implication forces domain null measurability. -/
private lemma IsLebesgueMeasurableFunction.nullMeasurableSet_of_reverse_coordinates_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hReverse :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  have hNullFromTrue :
      True →
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
      (IsLebesgueMeasurableFunction.reverse_coordinates_zero_iff_true_imp
      (n := n) (Ω := Ω) (f := f)).1 hReverse
  exact hNullFromTrue trivial

/-- In codimension `0`, if `Ω` is not null measurable,
then no map `f : Ω → ℝ^0` can be Lebesgue measurable. -/
lemma IsLebesgueMeasurableFunction.not_zero_of_not_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ IsLebesgueMeasurableFunction n 0 Ω f := by
  intro hf
  exact hΩ hf.1

/-- In codimension `0`, non-null-measurable `Ω` gives a
fixed-map counterexample with vacuous coordinate measurability and failed
vector-valued measurability. -/
lemma IsLebesgueMeasurableFunction.coordinates_and_not_zero_of_not_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ∧
      ¬ IsLebesgueMeasurableFunction n 0 Ω f := by
  refine ⟨?_, ?_⟩
  · exact IsLebesgueMeasurableFunction.coordinates_zero
      (n := n) (Ω := Ω) (f := f)
  · exact
      IsLebesgueMeasurableFunction.not_zero_of_not_nullMeasurableSet
        (n := n) (Ω := Ω) (f := f) hΩ

/-- In codimension `0`, if `Ω` is not null measurable then
the reverse coordinate implication cannot hold for any fixed map `f : Ω → ℝ^0`. -/
private lemma IsLebesgueMeasurableFunction.not_reverse_coordinates_zero_of_not_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f) := by
  intro hReverse
  exact
    IsLebesgueMeasurableFunction.not_zero_of_not_nullMeasurableSet
      (n := n) (Ω := Ω) (f := f) hΩ
      (hReverse (IsLebesgueMeasurableFunction.coordinates_zero
        (n := n) (Ω := Ω) (f := f)))

/-- In codimension `0`, if `Ω` is not null measurable then
the reverse coordinate implication is equivalent to `False`. -/
private lemma IsLebesgueMeasurableFunction.reverse_coordinates_zero_iff_false
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    (((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f) ↔ False) := by
  constructor
  · intro hReverse
    exact
      (IsLebesgueMeasurableFunction.not_reverse_coordinates_zero_of_not_nullMeasurableSet
        (n := n) (Ω := Ω) (f := f) hΩ) hReverse
  · intro hFalse
    exact False.elim hFalse

/-- In codimension `0`, a reverse coordinate implication
combined with the vacuous coordinate hypothesis contradicts non-null-measurability
of `Ω`. -/
private lemma IsLebesgueMeasurableFunction.false_of_reverse_coordinates_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hReverse :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) :
    False := by
  have hMeas : IsLebesgueMeasurableFunction n 0 Ω f := hReverse hcoord
  exact hΩ hMeas.1

/-- In codimension `0`, the reverse coordinate implication
is equivalent to domain null measurability. -/
lemma IsLebesgueMeasurableFunction.reverse_coordinates_zero_iff
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      IsLebesgueMeasurableFunction n 0 Ω f) ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · intro hReverse
    exact IsLebesgueMeasurableFunction.nullMeasurableSet_of_reverse_coordinates_zero
      (n := n) (Ω := Ω) (f := f) hReverse
  · intro hΩ
    exact IsLebesgueMeasurableFunction.of_coordinates_zero_of_nullMeasurableSet
      (n := n) (Ω := Ω) (f := f) hΩ

/-- Given coordinate measurability for a map into `ℝ^0`, vector Lebesgue measurability
is equivalent to null measurability of the domain. -/
private lemma IsLebesgueMeasurableFunction.zero_iff_of_coordinates
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    (IsLebesgueMeasurableFunction n 0 Ω f ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  constructor
  · intro hf
    exact hf.1
  · intro hΩ
    exact (IsLebesgueMeasurableFunction.of_coordinates_zero_of_nullMeasurableSet
      (n := n) (Ω := Ω) (f := f) hΩ) hcoord

/-- If the domain is not null measurable, coordinate measurability of a map into
`ℝ^0` does not imply domain null measurability. -/
private lemma IsLebesgueMeasurableFunction.not_nullMeasurableSet_from_coordinates_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  intro hImp
  have hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) :=
    IsLebesgueMeasurableFunction.coordinates_zero (n := n) (Ω := Ω) (f := f)
  exact hΩ (hImp hcoord)

/-- In codimension `0`, the coordinate characterization's full biconditional is
equivalent to null measurability of the domain. -/
lemma IsLebesgueMeasurableFunction.coordinates_iff_zero_iff_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  calc
    (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ↔
        IsLebesgueMeasurableFunction n 0 Ω f :=
      IsLebesgueMeasurableFunction.coordinates_iff_zero_iff
        (n := n) (Ω := Ω) (f := f)
    _ ↔ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
      IsLebesgueMeasurableFunction.iff_nullMeasurableSet_zero
        (n := n) (Ω := Ω) (f := f)

/-- In codimension `0`, if `Ω` is not null measurable,
then the coordinate characterization's biconditional fails for any `f : Ω → ℝ^0`. -/
lemma IsLebesgueMeasurableFunction.not_coordinates_iff_zero_of_not_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) := by
  intro hIff
  exact hΩ
    ((IsLebesgueMeasurableFunction.coordinates_iff_zero_iff_nullMeasurableSet
      (n := n) (Ω := Ω) (f := f)).1 hIff)

/-- In codimension `0`, failure of the coordinate characterization's
biconditional is equivalent to failure of domain null measurability. -/
lemma IsLebesgueMeasurableFunction.not_coordinates_iff_zero_iff
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    (¬ (IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))) ↔
      ¬ MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · intro hNotIff
    intro hΩ
    apply hNotIff
    exact (IsLebesgueMeasurableFunction.coordinates_iff_zero_iff_nullMeasurableSet
      (n := n) (Ω := Ω) (f := f)).2 hΩ
  · intro hNotΩ
    exact IsLebesgueMeasurableFunction.not_coordinates_iff_zero_of_not_nullMeasurableSet
      (n := n) (Ω := Ω) (f := f) hNotΩ

/-- In codimension `0`, non-null-measurable `Ω` produces
an explicit counterexample map to the unguarded biconditional. -/
lemma IsLebesgueMeasurableFunction.exists_not_coordinates_iff_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ∃ f : Ω → EuclideanSpace ℝ (Fin 0),
      ¬ (IsLebesgueMeasurableFunction n 0 Ω f ↔
        ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) := by
  refine ⟨fun _ => 0, ?_⟩
  exact IsLebesgueMeasurableFunction.not_coordinates_iff_zero_of_not_nullMeasurableSet
    (n := n) (Ω := Ω) (f := fun _ => 0) hΩ

/-- In codimension `0`, non-null-measurable `Ω` yields a
specific map whose coordinate functions are vacuously measurable while the map
itself is not Lebesgue measurable. -/
lemma IsLebesgueMeasurableFunction.exists_coordinates_and_not_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ∃ f : Ω → EuclideanSpace ℝ (Fin 0),
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) ∧
        ¬ IsLebesgueMeasurableFunction n 0 Ω f := by
  refine ⟨fun _ => 0, ?_⟩
  exact
    IsLebesgueMeasurableFunction.coordinates_and_not_zero_of_not_nullMeasurableSet
      (n := n) (Ω := Ω) (f := fun _ => 0) hΩ

/-- For a map into `ℝ^0`, the equivalence of vector and coordinate measurability
implies null measurability of the domain. -/
private lemma IsLebesgueMeasurableFunction.nullMeasurableSet_of_coordinates_iff_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hIff : IsLebesgueMeasurableFunction n 0 Ω f ↔
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  exact (IsLebesgueMeasurableFunction.coordinates_iff_zero_iff_nullMeasurableSet
    (n := n) (Ω := Ω) (f := f)).1 hIff

/-- In codimension `0`, combining a fixed coordinate
hypothesis with any reverse-direction implication forces domain null
measurability. -/
private lemma IsLebesgueMeasurableFunction.nullMeasurableSet_of_coordinates_and_reverse_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hReverse :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  exact (hReverse hcoord).1

/-- In codimension `0`, if `Ω` is not null measurable
then no reverse-direction implication can hold for a fixed coordinate
hypothesis. -/
private lemma IsLebesgueMeasurableFunction.false_of_not_nullMeasurableSet_coordinates_reverse_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hReverse :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) :
    False := by
  exact hΩ
    (IsLebesgueMeasurableFunction.nullMeasurableSet_of_coordinates_and_reverse_zero
      (n := n) (Ω := Ω) (f := f) hcoord hReverse)

/-- In codimension `0`, coordinatewise scalar
measurability together with domain null measurability implies vector
measurability. -/
private lemma IsLebesgueMeasurableFunction.zero_of_coordinates_and_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hΩ :
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLebesgueMeasurableFunction n 0 Ω f := by
  exact
    (IsLebesgueMeasurableFunction.zero_iff_of_coordinates
      (n := n) (Ω := Ω) (f := f) hcoord).2 hΩ

/-- In codimension `0`, coordinatewise scalar
measurability together with failure of domain null measurability rules out vector
measurability. -/
private lemma IsLebesgueMeasurableFunction.not_zero_of_coordinates_and_not_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j))
    (hΩ :
      ¬ MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ¬ IsLebesgueMeasurableFunction n 0 Ω f := by
  intro hf
  have hΩ' :
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
    (IsLebesgueMeasurableFunction.zero_iff_of_coordinates
      (n := n) (Ω := Ω) (f := f) hcoord).1 hf
  exact hΩ hΩ'

/-- Given coordinate measurability for a map into `ℝ^0`, domain null measurability
is equivalent to the implication from coordinate measurability to vector measurability. -/
private lemma IsLebesgueMeasurableFunction.nullMeasurableSet_iff_reverse_zero_of_coordinates
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    (MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) ↔
      ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        IsLebesgueMeasurableFunction n 0 Ω f) := by
  constructor
  · intro hΩ
    exact IsLebesgueMeasurableFunction.of_coordinates_zero_of_nullMeasurableSet
      (n := n) (Ω := Ω) (f := f) hΩ
  · intro hReverse
    exact (hReverse hcoord).1

/-- Given coordinate measurability for a map into `ℝ^0`, vector measurability
is equivalent to the implication from coordinate measurability to domain null measurability. -/
private lemma IsLebesgueMeasurableFunction.zero_iff_coordinates_imp_nullMeasurableSet
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hcoord :
      ∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) :
    IsLebesgueMeasurableFunction n 0 Ω f ↔
      ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  constructor
  · intro hf
    intro _hcoord
    exact hf.1
  · intro hNullFromCoord
    have hΩ :
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
      hNullFromCoord hcoord
    exact
      IsLebesgueMeasurableFunction.zero_of_coordinates_and_nullMeasurableSet
        (n := n) (Ω := Ω) (f := f) hcoord hΩ

/-- For a map into `ℝ^0`, the implication from coordinate measurability to domain
null measurability is equivalent to domain null measurability. -/
private lemma IsLebesgueMeasurableFunction.coordinates_imp_nullMeasurableSet_zero_iff
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)} :
    ((∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) ↔
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · intro hReverseSubgoal
    exact hReverseSubgoal
      (IsLebesgueMeasurableFunction.coordinates_zero (n := n) (Ω := Ω) (f := f))
  · intro hΩ
    intro _hcoord
    exact hΩ

/-- For a map into `ℝ^0`, the implication from coordinate measurability to domain
null measurability implies domain null measurability. -/
private lemma IsLebesgueMeasurableFunction.nullMeasurableSet_of_coordinates_imp_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin 0)}
    (hReverseSubgoal :
      (∀ j : Fin 0, IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j)) →
        MeasureTheory.NullMeasurableSet Ω
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  exact
    (IsLebesgueMeasurableFunction.coordinates_imp_nullMeasurableSet_zero_iff
      (n := n) (Ω := Ω) (f := f)).1 hReverseSubgoal

/-- If `Ω` is measurable, then coordinatewise scalar
measurability is equivalent to vector-valued Lebesgue measurability in every
target dimension. -/
lemma IsLebesgueMeasurableFunction.iff_coordinates_of_measurableSet
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hΩ : MeasurableSet Ω) :
    IsLebesgueMeasurableFunction n m Ω f ↔
      ∀ j : Fin m,
        IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  exact
    IsLebesgueMeasurableFunction.iff_coordinates_of_pos_or_nullMeasurableSet
      (n := n) (m := m) (Ω := Ω) (f := f) (Or.inr hΩ.nullMeasurableSet)

/-- For positive target dimension, a map on a Euclidean subset is Lebesgue measurable
if and only if each coordinate function is Lebesgue measurable. -/
theorem IsLebesgueMeasurableFunction.iff_coordinates_of_pos
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} (hm : 0 < m) :
    IsLebesgueMeasurableFunction n m Ω f ↔
      ∀ j : Fin m,
        IsLebesgueMeasurableScalarFunction n Ω (fun x => f x j) := by
  exact IsLebesgueMeasurableFunction.coordinates_iff_of_pos hm

/-- Composing a scalar Lebesgue measurable function with a
continuous scalar map preserves scalar measurability. -/
lemma IsLebesgueMeasurableScalarFunction.comp_continuous
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hf : IsLebesgueMeasurableScalarFunction n Ω f) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => φ (f x)) := by
  refine ⟨hf.1, ?_⟩
  intro V hV
  have hPreOpen : IsOpen (φ ⁻¹' V) := hV.preimage hφ
  rcases hf.2 (φ ⁻¹' V) hPreOpen with ⟨E, hENull, hEq⟩
  refine ⟨E, hENull, ?_⟩
  simpa only [Set.preimage_preimage, Function.comp_def] using hEq

/-- The absolute value of a scalar Lebesgue measurable
function is scalar Lebesgue measurable. -/
lemma IsLebesgueMeasurableScalarFunction.abs
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ}
    (hf : IsLebesgueMeasurableScalarFunction n Ω f) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => |f x|) := by
  exact
    IsLebesgueMeasurableScalarFunction.comp_continuous
      (φ := fun t => |t|) continuous_abs hf

/-- The positive and negative truncations `max(f,0)` and
`min(f,0)` of a scalar Lebesgue measurable function are scalar measurable. -/
lemma IsLebesgueMeasurableScalarFunction.max_min_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ}
    (hf : IsLebesgueMeasurableScalarFunction n Ω f) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => max (f x) 0) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => min (f x) 0) := by
  refine ⟨?_, ?_⟩
  · exact
      IsLebesgueMeasurableScalarFunction.comp_continuous
        (φ := fun t => max t 0) (continuous_id.max continuous_const) hf
  · exact
      IsLebesgueMeasurableScalarFunction.comp_continuous
        (φ := fun t => min t 0) (continuous_id.min continuous_const) hf

/-- The absolute value, positive truncation `max(f, 0)`, and negative truncation
`min(f, 0)` of a scalar Lebesgue measurable function are Lebesgue measurable. -/
theorem IsLebesgueMeasurableScalarFunction.abs_max_min_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → ℝ}
    (hf : IsLebesgueMeasurableScalarFunction n Ω f) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => |f x|) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => max (f x) 0) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => min (f x) 0) := by
  refine ⟨IsLebesgueMeasurableScalarFunction.abs hf, ?_⟩
  exact IsLebesgueMeasurableScalarFunction.max_min_zero hf

/-- Two scalar measurable functions form a measurable
`ℝ²`-valued pair map. -/
lemma IsLebesgueMeasurableScalarFunction.pair
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : Ω → ℝ}
    (hu : IsLebesgueMeasurableScalarFunction n Ω u)
    (hv : IsLebesgueMeasurableScalarFunction n Ω v) :
    IsLebesgueMeasurableFunction n 2 Ω (fun x => !₂[u x, v x]) := by
  have hIff :
      IsLebesgueMeasurableFunction n 2 Ω (fun x => !₂[u x, v x]) ↔
        ∀ j : Fin 2, IsLebesgueMeasurableScalarFunction n Ω (fun x => (!₂[u x, v x]) j) :=
    IsLebesgueMeasurableFunction.iff_coordinates_of_pos_or_nullMeasurableSet
      (n := n) (m := 2) (Ω := Ω) (f := fun x => !₂[u x, v x]) (Or.inl (by decide))
  refine hIff.2 ?_
  intro j
  fin_cases j
  · simpa using hu
  · simpa using hv

/-- Composing a measurable vector map into `ℝ^m` with a
continuous scalar map yields a measurable scalar function. -/
lemma IsLebesgueMeasurableFunction.comp_continuous_scalar
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : Ω → EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : IsLebesgueMeasurableFunction n m Ω F)
    (hφ : Continuous φ) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => φ (F x)) := by
  refine ⟨hF.1, ?_⟩
  intro V hV
  have hPreOpen : IsOpen (φ ⁻¹' V) := hV.preimage hφ
  rcases hF.2 (φ ⁻¹' V) hPreOpen with ⟨E, hENull, hEq⟩
  refine ⟨E, hENull, ?_⟩
  simpa only [Set.preimage_preimage, Function.comp_def] using hEq

/-- Binary scalar operations induced by a continuous map
`ℝ² → ℝ` preserve scalar Lebesgue measurability. -/
lemma IsLebesgueMeasurableScalarFunction.binary_continuous
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : Ω → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsLebesgueMeasurableScalarFunction n Ω u)
    (hv : IsLebesgueMeasurableScalarFunction n Ω v)
    (hψ : Continuous ψ) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => ψ (!₂[u x, v x])) := by
  have hPair :
      IsLebesgueMeasurableFunction n 2 Ω (fun x => !₂[u x, v x]) :=
    IsLebesgueMeasurableScalarFunction.pair
      (n := n) (Ω := Ω) (u := u) (v := v) hu hv
  exact
    IsLebesgueMeasurableFunction.comp_continuous_scalar
      (n := n) (m := 2) (Ω := Ω) (F := fun x => !₂[u x, v x]) (φ := ψ) hPair hψ

/-- Composing a scalar measurable function with a
continuous map on an open subtype preserves scalar measurability. -/
lemma IsLebesgueMeasurableScalarFunction.comp_continuous_openSubtype
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : Ω → ℝ} {W : Set ℝ} {φ : W → ℝ}
    (hu : IsLebesgueMeasurableScalarFunction n Ω u)
    (_hW : IsOpen W)
    (huW : ∀ x : Ω, u x ∈ W)
    (hφ : Continuous φ) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => φ ⟨u x, huW x⟩) := by
  refine ⟨hu.1, ?_⟩
  intro V hV
  have hPreOpen : IsOpen (φ ⁻¹' V) := hV.preimage hφ
  rcases (isOpen_induced_iff.mp hPreOpen) with ⟨U, hUOpen, hUeq⟩
  rcases hu.2 U hUOpen with ⟨E, hENull, hEq⟩
  refine ⟨E, hENull, ?_⟩
  have hCompPreimage :
      (fun x : Ω => φ ⟨u x, huW x⟩) ⁻¹' V = u ⁻¹' U := by
    ext x
    constructor
    · intro hx
      have hx' : (⟨u x, huW x⟩ : W) ∈ φ ⁻¹' V := hx
      have hx'' : (⟨u x, huW x⟩ : W) ∈ Subtype.val ⁻¹' U := by
        exact hUeq.symm ▸ hx'
      exact hx''
    · intro hx
      have hx' : (⟨u x, huW x⟩ : W) ∈ Subtype.val ⁻¹' U := hx
      have hx'' : (⟨u x, huW x⟩ : W) ∈ φ ⁻¹' V := by
        exact hUeq ▸ hx'
      exact hx''
  calc
    Subtype.val '' ((fun x : Ω => φ ⟨u x, huW x⟩) ⁻¹' V) = Subtype.val '' (u ⁻¹' U) := by
      rw [hCompPreimage]
    _ = Ω ∩ E := hEq

/-- The sum, difference, product, maximum, and minimum of two scalar Lebesgue
measurable functions are Lebesgue measurable. Their quotient is Lebesgue measurable
when the denominator is nonzero at every point of the domain. -/
theorem IsLebesgueMeasurableScalarFunction.add_sub_mul_max_min_div
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : Ω → ℝ}
    (hf : IsLebesgueMeasurableScalarFunction n Ω f)
    (hg : IsLebesgueMeasurableScalarFunction n Ω g) :
    IsLebesgueMeasurableScalarFunction n Ω (fun x => f x + g x) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => f x - g x) ∧
    IsLebesgueMeasurableScalarFunction n Ω (fun x => f x * g x) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => max (f x) (g x)) ∧
      IsLebesgueMeasurableScalarFunction n Ω (fun x => min (f x) (g x)) ∧
      ((∀ x : Ω, g x ≠ 0) →
        IsLebesgueMeasurableScalarFunction n Ω (fun x => f x / g x)) := by
  have hAddCont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0 + p 1) :=
    (EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous
  have hSubCont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0 - p 1) :=
    (EuclideanSpace.proj 0).continuous.sub (EuclideanSpace.proj 1).continuous
  have hMulCont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p 0 * p 1) :=
    (EuclideanSpace.proj 0).continuous.mul (EuclideanSpace.proj 1).continuous
  have hMaxCont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => max (p 0) (p 1)) :=
    (EuclideanSpace.proj 0).continuous.max (EuclideanSpace.proj 1).continuous
  have hMinCont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => min (p 0) (p 1)) :=
    (EuclideanSpace.proj 0).continuous.min (EuclideanSpace.proj 1).continuous
  have hAdd :
      IsLebesgueMeasurableScalarFunction n Ω (fun x => f x + g x) := by
    simpa using
      (IsLebesgueMeasurableScalarFunction.binary_continuous
        (n := n) (Ω := Ω) (u := f) (v := g) (ψ := fun p => p 0 + p 1)
        hf hg hAddCont)
  have hSub :
      IsLebesgueMeasurableScalarFunction n Ω (fun x => f x - g x) := by
    simpa using
      (IsLebesgueMeasurableScalarFunction.binary_continuous
        (n := n) (Ω := Ω) (u := f) (v := g) (ψ := fun p => p 0 - p 1)
        hf hg hSubCont)
  have hMul :
      IsLebesgueMeasurableScalarFunction n Ω (fun x => f x * g x) := by
    simpa using
      (IsLebesgueMeasurableScalarFunction.binary_continuous
        (n := n) (Ω := Ω) (u := f) (v := g) (ψ := fun p => p 0 * p 1)
        hf hg hMulCont)
  have hMax :
      IsLebesgueMeasurableScalarFunction n Ω (fun x => max (f x) (g x)) := by
    simpa using
      (IsLebesgueMeasurableScalarFunction.binary_continuous
        (n := n) (Ω := Ω) (u := f) (v := g) (ψ := fun p => max (p 0) (p 1))
        hf hg hMaxCont)
  have hMin :
      IsLebesgueMeasurableScalarFunction n Ω (fun x => min (f x) (g x)) := by
    simpa using
      (IsLebesgueMeasurableScalarFunction.binary_continuous
        (n := n) (Ω := Ω) (u := f) (v := g) (ψ := fun p => min (p 0) (p 1))
        hf hg hMinCont)
  refine ⟨hAdd, hSub, hMul, hMax, hMin, ?_⟩
  intro hgnz
  have hInv :
      IsLebesgueMeasurableScalarFunction n Ω (fun x => (g x)⁻¹) := by
    have hMemNonzero : ∀ x : Ω, g x ∈ ({t : ℝ | t ≠ 0}) := by
      intro x
      exact hgnz x
    exact
      IsLebesgueMeasurableScalarFunction.comp_continuous_openSubtype
        (n := n) (Ω := Ω) (u := g) (W := {t : ℝ | t ≠ 0})
        (φ := fun t : {t : ℝ // t ≠ 0} => (t : ℝ)⁻¹)
        hg isOpen_ne hMemNonzero Real.continuous_inv
  have hMulInv :
      IsLebesgueMeasurableScalarFunction n Ω (fun x => f x * (g x)⁻¹) := by
    simpa using
      (IsLebesgueMeasurableScalarFunction.binary_continuous
        (n := n) (Ω := Ω) (u := f) (v := fun x => (g x)⁻¹) (ψ := fun p => p 0 * p 1)
        hf hInv hMulCont)
  simpa [div_eq_mul_inv] using hMulInv
