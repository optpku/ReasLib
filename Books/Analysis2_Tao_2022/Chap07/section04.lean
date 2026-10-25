module
public import ReasLib.MeasureTheory.OuterMeasure.Caratheodory
public import ReasLib.Topology.CoordinateBox
public import ReasLib.MeasureTheory.Lebesgue.Euclidean

@[expose] public section

section Chap07
section Section04

/-- Definition 7.5 (Lebesgue measurability): a set `E ⊆ ℝ^n` is Lebesgue measurable iff
for every set `A ⊆ ℝ^n`, one has
`m*(A) = m*(A ∩ E) + m*(A \ E)`, where `m*` is Lebesgue outer measure. -/
def isLebesgueMeasurable (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (MeasureTheory.volume.toOuterMeasure).IsCaratheodory E

/-- The Lebesgue measure `m(E)` as a function defined on Lebesgue measurable sets. -/
noncomputable def lebesgueMeasureOfSet (n : ℕ) :
    {E : Set (EuclideanSpace ℝ (Fin n)) // isLebesgueMeasurable n E} → ENNReal :=
  fun E => (MeasureTheory.volume.toOuterMeasure) E.1

section
variable (n : ℕ) (hn : 1 ≤ n)

/- The index of the last coordinate in `Fin n` when `n ≥ 1`.
(Source declaration: `lastCoordinateIndex_lt`.) -/
#check (Nat.sub_one_lt (Nat.ne_of_gt (Nat.succ_le_iff.mp hn)) : n - 1 < n)
end

/-- The `Fin n` index corresponding to the last coordinate when `n ≥ 1`. -/
def lastCoordinateIndex (n : ℕ) (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_one_lt (Nat.ne_of_gt (Nat.succ_le_iff.mp hn))⟩

section
variable (n : ℕ) (hn : 1 ≤ n)

/- Helper for Lemma 7.2: continuity of the last-coordinate projection on `ℝ^n`. 
Source declaration: `helperForLemma_7_2_lastCoordinateProjectionContinuous`. -/
#check (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) (lastCoordinateIndex n hn) : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x (lastCoordinateIndex n hn)))
end

section
variable (n : ℕ) (hn : 1 ≤ n)

/- Helper for Lemma 7.2: the positivity half-space is open in `ℝ^n`. 
Source declaration: `helperForLemma_7_2_halfSpaceIsOpen`. -/
#check (IsOpen.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) (lastCoordinateIndex n hn)) isOpen_Ioi : IsOpen ({x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoordinateIndex n hn)} :
      Set (EuclideanSpace ℝ (Fin n))))
end

section
variable (n : ℕ) {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E)

/- Helper for Lemma 7.2: every open subset of `ℝ^n` is Lebesgue measurable. 
Source declaration: `helperForLemma_7_2_isLebesgueMeasurable_of_isOpen`. -/
#check (MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume E hE.measurableSet : isLebesgueMeasurable n E)
end

section
variable (n : ℕ) (hn : 1 ≤ n)

/- Lemma 7.2 (Half-spaces are measurable): in `ℝ^n` with `n ≥ 1`, the open half-space
`{(x_1, …, x_n) : x_n > 0}` (encoded via the last coordinate index) is Lebesgue measurable. 
Source declaration: `halfSpace_isLebesgueMeasurable`. -/
#check (MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume _ (IsOpen.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) (lastCoordinateIndex n hn)) isOpen_Ioi).measurableSet : isLebesgueMeasurable n
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoordinateIndex n hn)})
end

section
variable (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n)))

/- Helper for Lemma 7.3: preimage of a translated image under the same translation. 
Source declaration: `helperForLemma_7_3_preimage_add_image`. -/
#check (Set.preimage_image_eq E (fun _ _ h => add_left_cancel (a := x) h) : (fun y : EuclideanSpace ℝ (Fin n) => x + y) ⁻¹'
      ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) = E)
end

/- Helper for Lemma 7.3: preimage of an intersection with a translated image. 
Source declaration: `helperForLemma_7_3_preimage_add_inter`. -/
/- Implementation: `MeasureTheory.Lebesgue.preimage_add_inter_image` (private). -/

/- Helper for Lemma 7.3: preimage of a set difference with a translated image. 
Source declaration: `helperForLemma_7_3_preimage_add_diff`. -/
/- Implementation: `MeasureTheory.Lebesgue.preimage_add_diff_image` (private). -/

/- Helper for Lemma 7.3: translation preserves Lebesgue measurability and volume. 
Source declaration: `helperForLemma_7_3_translation_preserves_measurability_and_volume`. -/
#check (MeasureTheory.Lebesgue.isCaratheodory_image_add_and_volume : ∀ (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (hE : isLebesgueMeasurable n E),
    isLebesgueMeasurable n ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) ∧
      MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) =
        MeasureTheory.volume E)

/-- Helper for Lemma 7.3: finite unions and finite intersections of measurable sets are measurable.
-/
private lemma helperForLemma_7_3_finite_union_and_intersection (n N : ℕ)
    (E : Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hE : ∀ j : Fin N, isLebesgueMeasurable n (E j)) :
    isLebesgueMeasurable n (⋃ j, E j) ∧ isLebesgueMeasurable n (⋂ j, E j) := by
  have hUnion : isLebesgueMeasurable n (⋃ j, E j) := by
    unfold isLebesgueMeasurable
    simpa using
      (MeasureTheory.OuterMeasure.IsCaratheodory.biUnion_of_finite
        (m := MeasureTheory.volume.toOuterMeasure)
        (s := E)
        (t := (Set.univ : Set (Fin N)))
        (Set.toFinite (Set.univ : Set (Fin N)))
        (by
          intro i hi
          simpa [isLebesgueMeasurable] using hE i))
  have hUnionCompl : isLebesgueMeasurable n (⋃ j, (E j)ᶜ) := by
    unfold isLebesgueMeasurable
    simpa using
      (MeasureTheory.OuterMeasure.IsCaratheodory.biUnion_of_finite
        (m := MeasureTheory.volume.toOuterMeasure)
        (s := fun j : Fin N => (E j)ᶜ)
        (t := (Set.univ : Set (Fin N)))
        (Set.toFinite (Set.univ : Set (Fin N)))
        (by
          intro i hi
          have hiMeas : isLebesgueMeasurable n (E i) := hE i
          exact MeasureTheory.OuterMeasure.isCaratheodory_compl
            (MeasureTheory.volume.toOuterMeasure)
            (by simpa [isLebesgueMeasurable] using hiMeas)))
  have hInter : isLebesgueMeasurable n (⋂ j, E j) := by
    have hEq : (⋂ j, E j) = (⋃ j, (E j)ᶜ)ᶜ := by
      ext x
      simp
    rw [hEq]
    unfold isLebesgueMeasurable at hUnionCompl ⊢
    exact MeasureTheory.OuterMeasure.isCaratheodory_compl
      (MeasureTheory.volume.toOuterMeasure) hUnionCompl
  exact ⟨hUnion, hInter⟩

section
variable (n : ℕ) (i : Fin n)

/- Helper for Lemma 7.3: continuity of each coordinate projection on `ℝ^n`. 
Source declaration: `helperForLemma_7_3_coordinateProjectionContinuous`. -/
#check (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) (i) : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i))
end

/- Helper for Lemma 7.3: coordinate open boxes and coordinate closed boxes are measurable. 
Source declaration: `helperForLemma_7_3_coordinate_open_closed_boxes_measurable`. -/
#check (MeasureTheory.Lebesgue.isCaratheodory_coordinateBoxes : ∀ (n : ℕ)
    (a b : EuclideanSpace ℝ (Fin n)),
    isLebesgueMeasurable n {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i < x i ∧ x i < b i} ∧
      isLebesgueMeasurable n
        {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i})

section
variable (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (hE0 : (MeasureTheory.volume.toOuterMeasure) E = 0)

/- Helper for Lemma 7.3: a set of outer measure zero is Carathéodory-measurable. 
Source declaration: `helperForLemma_7_3_outerMeasure_zero_implies_measurable`. -/
#check (MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero MeasureTheory.volume hE0 : isLebesgueMeasurable n E)
end

/-- Lemma 7.3 (Properties of measurable sets):
(a) complements of measurable sets are measurable;
(b) translation preserves measurability and volume;
(c) measurable sets are closed under finite unions and intersections of two sets;
(d) measurable sets are closed under finite unions and intersections over `Fin N`;
(e) every coordinate open box and coordinate closed box in `ℝ^n` is measurable;
(f) sets of outer measure zero are measurable. -/
theorem measurableSet_properties (n : ℕ) :
    (∀ E : Set (EuclideanSpace ℝ (Fin n)),
      isLebesgueMeasurable n E → isLebesgueMeasurable n Eᶜ) ∧
    (∀ (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)),
      isLebesgueMeasurable n E →
        isLebesgueMeasurable n ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) ∧
          MeasureTheory.volume ((fun y : EuclideanSpace ℝ (Fin n) => x + y) '' E) =
            MeasureTheory.volume E) ∧
    (∀ E₁ E₂ : Set (EuclideanSpace ℝ (Fin n)),
      isLebesgueMeasurable n E₁ →
        isLebesgueMeasurable n E₂ →
          isLebesgueMeasurable n (E₁ ∩ E₂) ∧ isLebesgueMeasurable n (E₁ ∪ E₂)) ∧
    (∀ (N : ℕ) (E : Fin N → Set (EuclideanSpace ℝ (Fin n))),
      (∀ j : Fin N, isLebesgueMeasurable n (E j)) →
        isLebesgueMeasurable n (⋃ j, E j) ∧ isLebesgueMeasurable n (⋂ j, E j)) ∧
    (∀ a b : EuclideanSpace ℝ (Fin n),
      isLebesgueMeasurable n {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i < x i ∧ x i < b i} ∧
        isLebesgueMeasurable n
          {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a i ≤ x i ∧ x i ≤ b i}) ∧
    (∀ E : Set (EuclideanSpace ℝ (Fin n)),
      (MeasureTheory.volume.toOuterMeasure) E = 0 → isLebesgueMeasurable n E) := by
  constructor
  · intro E hE
    unfold isLebesgueMeasurable at hE ⊢
    exact MeasureTheory.OuterMeasure.isCaratheodory_compl (MeasureTheory.volume.toOuterMeasure) hE
  constructor
  · intro E x hE
    exact MeasureTheory.Lebesgue.isCaratheodory_image_add_and_volume n E x hE
  constructor
  · intro E₁ E₂ hE₁ hE₂
    unfold isLebesgueMeasurable at hE₁ hE₂ ⊢
    constructor
    · exact (MeasureTheory.volume.toOuterMeasure).isCaratheodory_inter hE₁ hE₂
    · exact (MeasureTheory.volume.toOuterMeasure).isCaratheodory_union hE₁ hE₂
  constructor
  · intro N E hE
    exact helperForLemma_7_3_finite_union_and_intersection n N E hE
  constructor
  · intro a b
    exact MeasureTheory.Lebesgue.isCaratheodory_coordinateBoxes n a b
  · intro E hE0
    exact MeasureTheory.Measure.isCaratheodory_of_measure_eq_zero MeasureTheory.volume hE0

section
variable {α : Type*} (mStar : MeasureTheory.OuterMeasure α)

/- The measure induced by an outer measure on its Carathéodory measurable sets. 
Source declaration: `outerMeasureRestrictedMeasure`. -/
#check (MeasureTheory.OuterMeasure.toMeasure (ms := mStar.caratheodory) mStar le_rfl : @MeasureTheory.Measure α mStar.caratheodory)
end

/- The induced measure agrees with the outer measure on Carathéodory sets. -/
section
variable {α : Type*} (mStar : MeasureTheory.OuterMeasure α) {E : Set α}
  (hE : mStar.IsCaratheodory E)
#check (MeasureTheory.toMeasure_apply mStar (ms := mStar.caratheodory) le_rfl hE :
  (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) E = mStar E)
end

/- Helper for Lemma 7.4: one member of a pairwise disjoint family is disjoint from the finite
union of all other members indexed by a `Finset` that does not contain it. 
Source declaration: `helperForLemma_7_4_disjoint_with_biUnion_of_finset`. -/
/- Implementation: `MeasureTheory.OuterMeasure.disjoint_biUnion_finset_of_not_mem` (private). -/

/- Helper for Lemma 7.4: finite additivity of an outer measure on intersections with a finite
pairwise disjoint family of Carathéodory measurable sets. 
Source declaration: `helperForLemma_7_4_outerMeasure_inter_biUnion_finset_eq_sum`. -/
#check (MeasureTheory.OuterMeasure.measure_inter_biUnion_finset : ∀ {α J : Type*}
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) (A : Set α)
    (s : Finset J),
    mStar (A ∩ ⋃ j ∈ (s : Set J), E j) = Finset.sum s (fun j => mStar (A ∩ E j)))

/- Helper for Lemma 7.4: finite additivity for the measure induced from an outer measure on its
Carathéodory measurable sets. 
Source declaration: `helperForLemma_7_4_restricted_measure_biUnion_univ_eq_sum`. -/
/- Implementation: `MeasureTheory.OuterMeasure.toMeasure_iUnion_fintype_eq_sum` (private). -/

/- Lemma 7.4 (Finite additivity): for a finite pairwise disjoint family `(E_j)_{j ∈ J}` of
`m*`-Carathéodory measurable sets, one has
`m*(A ∩ ⋃ j, E_j) = ∑ j, m*(A ∩ E_j)` for every `A` (equation (7.u101)); in particular, for
the restricted measure `m` induced by `m*` on `m*`-measurable sets,
`m(⋃ j, E_j) = ∑ j, m(E_j)` (equation (7.u102)). 
Source declaration: `outerMeasure_finite_additivity`. -/
#check (MeasureTheory.OuterMeasure.finite_additivity : ∀ {α J : Type*} [Fintype J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))) (A : Set α),
    mStar (A ∩ ⋃ j, E j) = ∑ j, mStar (A ∩ E j) ∧
      (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (⋃ j, E j) =
        ∑ j, (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (E j))

/-- Proposition 7.14: in a measure space `(X, 𝓜, m)`, if `A, B ∈ 𝓜` and `A ⊆ B`, then
`B \ A ∈ 𝓜` and `m(B \ A) + m(A) = m(B)` (equation (7.u109)). -/
theorem measurableSet_diff_and_measure_add_eq_of_subset {α : Type*} [MeasurableSpace α]
    (m : MeasureTheory.Measure α) (A B : Set α) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) :
    MeasurableSet (B \ A) ∧ m (B \ A) + m A = m B := by
  constructor
  · exact hB.diff hA
  · simpa [Set.inter_eq_right.mpr hAB] using
      (MeasureTheory.measure_diff_add_inter (μ := m) hA (s := B) (t := A))

section
variable {α J : Type*} [Countable J] (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α) (hMeas : ∀ j, mStar.IsCaratheodory (E j))

/- Helper for Lemma 7.5: a countable union of Carathéodory-measurable sets is Carathéodory
measurable. 
Source declaration: `helperForLemma_7_5_iUnion_isCaratheodory`. -/
#check (MeasurableSet.iUnion (m := mStar.caratheodory) hMeas : mStar.IsCaratheodory (⋃ j, E j))
end

/- Helper for Lemma 7.5: convert pairwise disjointness into the `Disjoint on` form used by
`measure_iUnion`. 
Source declaration: `helperForLemma_7_5_pairwise_disjoint_on`. -/
/- `Function.onFun` unfolds directly to the original pairwise-disjointness hypothesis. -/

section
variable {α J : Type*} [Countable J] (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α) (hMeas : ∀ j, mStar.IsCaratheodory (E j)) (hDisj : Pairwise (fun i j => Disjoint (E i) (E j)))

/- Helper for Lemma 7.5: the restricted measure of a countable pairwise disjoint union is the
sum of the restricted measures. 
Source declaration: `helperForLemma_7_5_restrictedMeasure_iUnion_eq_tsum`. -/
#check (MeasureTheory.measure_iUnion (μ := mStar.toMeasure (ms := mStar.caratheodory) le_rfl) hDisj hMeas : (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (⋃ j, E j) =
      ∑' j, (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (E j))
end

/- Lemma 7.5 (Countable additivity): for the measure obtained by restricting an outer measure
`m*` to its Carathéodory measurable sets, if `(E_j)_{j ∈ J}` is a countable pairwise disjoint
family of measurable sets, then `⋃ j, E_j` is measurable and
`m(⋃ j, E_j) = ∑' j, m(E_j)` (equation (7.u112), independent of enumeration). 
Source declaration: `outerMeasure_countable_additivity`. -/
#check (MeasureTheory.OuterMeasure.countable_additivity : ∀ {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))),
    mStar.IsCaratheodory (⋃ j, E j) ∧
      (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (⋃ j, E j) =
        ∑' j, (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (E j))

/- Lemma 7.6 (countable disjoint union measurable): if `m*` is an outer measure on `X`,
`m` is its restriction to `m*`-measurable sets, and `(E_j)_{j ∈ J}` is a countable pairwise
disjoint family of `m*`-measurable sets, then `E := ⋃ j, E_j` is `m*`-measurable and
`m(E) = ∑' j, m(E_j)` (equation (7.u124)). 
Source declaration: `outerMeasure_countable_disjoint_union_measurable`. -/
#check (MeasureTheory.OuterMeasure.countable_additivity : ∀ {α J : Type*} [Countable J]
    (mStar : MeasureTheory.OuterMeasure α) (E : J → Set α)
    (hMeas : ∀ j, mStar.IsCaratheodory (E j))
    (hDisj : Pairwise (fun i j => Disjoint (E i) (E j))),
    mStar.IsCaratheodory (⋃ j, E j) ∧
      (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (⋃ j, E j) =
        ∑' j, (mStar.toMeasure (ms := mStar.caratheodory) le_rfl) (E j))

/-- Lemma 7.7 ($\sigma$-algebra property): in a measurable space `(Ω, 𝓕)`, for a countable
family `(Ω_j)_{j ∈ J}` with each `Ω_j ∈ 𝓕`, both `⋃ j, Ω_j` and `⋂ j, Ω_j` belong to `𝓕`. -/
theorem measurableSet_iUnion_iInter_of_countable {α J : Type*} [MeasurableSpace α] [Countable J]
    (Ω : J → Set α) (hΩ : ∀ j : J, MeasurableSet (Ω j)) :
    MeasurableSet (⋃ j, Ω j) ∧ MeasurableSet (⋂ j, Ω j) := by
  constructor
  · simpa using MeasurableSet.iUnion hΩ
  · simpa using MeasurableSet.iInter hΩ

section
variable (n : ℕ) (a b : Fin n → ℝ)

/- Helper for Lemma 7.8: coordinate open boxes in `Fin n → ℝ` are open. 
Source declaration: `helperForLemma_7_8_coordinateOpenBox_isOpen_fun`. -/
#check (isOpen_set_pi (Set.toFinite (Set.univ : Set (Fin n))) (fun i _ => isOpen_Ioo (a := a i) (b := b i)) : IsOpen ((Set.univ : Set (Fin n)).pi (fun i => Set.Ioo (a i) (b i))))
end

section
variable (n : ℕ) (a b : Fin n → ℝ)
example : {x : Fin n → ℝ | ∀ i, a i < x i ∧ x i < b i} =
    (Set.univ : Set (Fin n)).pi (fun i => Set.Ioo (a i) (b i)) := by
  ext x
  simp [Set.mem_pi]
end

/- Helper for Lemma 7.8: every point of an open subset of `Fin n → ℝ` lies in a coordinate open
box contained in that open set. 
Source declaration: `helperForLemma_7_8_exists_coordinateOpenBox_subset_of_mem_fun`. -/
#check (CoordinateBox.exists_subset_of_mem_open : ∀ (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E) {x : Fin n → ℝ} (hx : x ∈ E),
    ∃ a b : Fin n → ℝ,
      x ∈ {y : Fin n → ℝ | ∀ i : Fin n, a i < y i ∧ y i < b i} ∧
      {y : Fin n → ℝ | ∀ i : Fin n, a i < y i ∧ y i < b i} ⊆ E)

/- Helper for Lemma 7.8: an open set in `Fin n → ℝ` is the union of all coordinate open boxes
contained in it. 
Source declaration: `helperForLemma_7_8_eq_iUnion_all_boxes_subset_fun`. -/
/- Implementation: `CoordinateBox.eq_iUnion_boxes_subset` (private). -/

/- Helper for Lemma 7.8: from the full coordinate-box cover of an open set in `Fin n → ℝ`,
extract a countable subcover. 
Source declaration: `helperForLemma_7_8_countable_subcover_of_all_boxes_fun`. -/
/- Implementation: `CoordinateBox.exists_countable_subcover` (private). -/

/- Helper for Lemma 7.8: every open subset of `Fin n → ℝ` is a union of countably many
coordinate open boxes. 
Source declaration: `helperForLemma_7_8_isOpen_eq_iUnion_countable_coordinateOpenBoxes_fun`. -/
#check (CoordinateBox.isOpen_eq_iUnion_countable : ∀ (n : ℕ)
    (E : Set (Fin n → ℝ)) (hE : IsOpen E),
    ∃ (I : Type) (_hI : Countable I) (a b : I → Fin n → ℝ),
      E = ⋃ k : I, {x : Fin n → ℝ | ∀ i : Fin n, a k i < x i ∧ x i < b k i})

/- Lemma 7.8: if `E ⊆ ℝ^n` is open in the Euclidean topology, then `E` is the union of a
finite or countable family of coordinate open boxes
`∏_{i=1}^n (a_{k,i}, b_{k,i})` (encoded as a countable index type). 
Source declaration: `isOpen_eq_iUnion_countable_coordinateOpenBoxes`. -/
#check (EuclideanSpace.isOpen_eq_iUnion_countable_coordinateBoxes : ∀ (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n))) (hE : IsOpen E),
    ∃ (I : Type) (_hI : Countable I) (a b : I → Fin n → ℝ),
      E = ⋃ k : I, {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, a k i < x i ∧ x i < b k i})

/-- Lemma 7.9 (Borel property): every open subset of `ℝ^n` and every closed subset of `ℝ^n`
is Lebesgue measurable. -/
lemma isLebesgueMeasurable_of_isOpen_or_isClosed (n : ℕ) :
    (∀ E : Set (EuclideanSpace ℝ (Fin n)), IsOpen E → isLebesgueMeasurable n E) ∧
      (∀ E : Set (EuclideanSpace ℝ (Fin n)), IsClosed E → isLebesgueMeasurable n E) := by
  constructor
  · intro E hE
    exact MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume E hE.measurableSet
  · intro E hE
    have hOpenCompl : IsOpen Eᶜ := hE.isOpen_compl
    have hMeasCompl : isLebesgueMeasurable n Eᶜ :=
      MeasureTheory.le_toOuterMeasure_caratheodory MeasureTheory.volume Eᶜ hOpenCompl.measurableSet
    have hCompl :
        ∀ A : Set (EuclideanSpace ℝ (Fin n)),
          isLebesgueMeasurable n A → isLebesgueMeasurable n Aᶜ :=
      (measurableSet_properties n).1
    have hMeasDoubleCompl : isLebesgueMeasurable n (Eᶜ)ᶜ := hCompl (Eᶜ) hMeasCompl
    simpa using hMeasDoubleCompl

section
variable (n : ℕ) (A B : Set (EuclideanSpace ℝ (Fin n))) (hAB : A ⊆ B) (hBzero : MeasureTheory.volume B = 0)

/- Proposition 7.15: if `A ⊆ B ⊆ ℝ^n`, `B` is Lebesgue measurable, and `m(B) = 0`,
then `A` is Lebesgue measurable and `m(A) = 0`. 
Source declaration: `isLebesgueMeasurable_and_volume_eq_zero_of_subset_of_volume_eq_zero`. -/
#check (MeasureTheory.Measure.isCaratheodory_and_measure_eq_zero_of_subset MeasureTheory.volume A B hAB hBzero : isLebesgueMeasurable n A ∧ MeasureTheory.volume A = 0)
end

/- Helper for Proposition 7.16: the rational coordinate cube in `Fin 2 → ℝ` is countable and
dense. 
Source declaration: `helperForProposition_7_16_rationalFunctionSet_countable_dense`. -/
/- Implementation: `MeasureTheory.Lebesgue.rationalFunctionSet_countable_dense` (private). -/

/- Helper for Proposition 7.16: the rational grid in `ℝ^2` is countable, dense, null, and
Lebesgue measurable. 
Source declaration: `helperForProposition_7_16_rationalGrid_countable_dense_zero_measurable`. -/
/- Implementation: `MeasureTheory.Lebesgue.rationalGrid_countable_dense_zero_isCaratheodory` (private). -/

/- Helper for Proposition 7.16: the unit square in `ℝ^2` is Lebesgue measurable and has
volume `1`. 
Source declaration: `helperForProposition_7_16_unitSquare_measurable_volume_one`. -/
/- Implementation: `MeasureTheory.Lebesgue.unitSquare_isCaratheodory_volume_one` (private). -/

section
variable (A Q : Set (EuclideanSpace ℝ (Fin 2))) (hQDense : Dense Q) (hQSubset : Q ⊆ Aᶜ)

/- Helper for Proposition 7.16: if a dense set is contained in `Aᶜ`, then `A` has empty
interior. 
Source declaration: `helperForProposition_7_16_emptyInterior_from_dense_complement`. -/
#check (interior_eq_empty_iff_dense_compl.mpr (Dense.mono hQSubset hQDense) : interior A = ∅)
end

/- Proposition 7.16: for
`A := [0,1]^2 \ ℚ^2 = {x ∈ ℝ^2 : (∀ i, 0 ≤ x_i ≤ 1) ∧ (∃ i, x_i ∉ ℚ)}`,
Original declaration: `unitSquare_diff_rationalPoints_isLebesgueMeasurable_volume_one_interior_empty`.
The set `A` is Lebesgue measurable, has Lebesgue measure `1`, and has empty interior. -/
#check (MeasureTheory.Lebesgue.unitSquare_diff_rationalPoints :
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | (∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1)} \
        {x | ∀ i : Fin 2, x i ∈ Set.range (fun q : ℚ => (q : ℝ))}
    isLebesgueMeasurable 2 A ∧ MeasureTheory.volume A = 1 ∧ interior A = ∅)

end Section04
end Chap07
