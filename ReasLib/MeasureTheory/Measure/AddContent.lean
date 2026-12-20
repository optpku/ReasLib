/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive contents and extension to measures

Finiteness and sigma-finiteness for additive contents are defined on the family
of sets where the content is specified. On a ring of sets, contents satisfy
inclusion–exclusion and give a lower bound on the content of a disjoint union
by the sum of the contents of its pieces.

A sigma-subadditive content on a semiring with a countable cover by finite-content
sets extends uniquely to a sigma-finite measure on the generated sigma-algebra.
The module also gives finite inclusion–exclusion formulas for real-valued contents
obtained from finite extended nonnegative values.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u

variable {Ω : Type u} {C : Set (Set Ω)}

namespace MeasureTheory.AddContent

/-- A content on the family `C` is finite if it takes a finite value on every member of `C`.
When `C` is a semiring, this is finiteness on every semiring set. -/
class IsFinite (μ : AddContent ℝ≥0∞ C) : Prop where
  /-- A finite content takes a finite value on every set in its defining family. -/
  lt_top : ∀ ⦃s : Set Ω⦄, s ∈ C → μ s < ⊤

/-- A content is finite exactly when it takes a finite value on every set in `C`. -/
theorem isFinite_iff (μ : AddContent ℝ≥0∞ C) :
    IsFinite μ ↔ ∀ s ∈ C, μ s < ⊤ := by
  constructor
  · intro hμ s hs
    exact hμ.lt_top hs
  · intro hμ
    exact ⟨fun s hs ↦ hμ s hs⟩

/-- A content on the family `C` is `σ`-finite if the ambient space is covered by a sequence of
sets in `C` of finite content. When `C` is a semiring, the sequence is a semiring cover. -/
class IsSigmaFinite (μ : AddContent ℝ≥0∞ C) : Prop where
  /-- A `σ`-finite content admits a countable cover of the ambient space by finite-content sets
  in its defining family. -/
  exists_covering_sequence :
    ∃ s : ℕ → Set Ω, (∀ n, s n ∈ C) ∧ (⋃ n, s n) = Set.univ ∧ ∀ n, μ (s n) < ⊤

/-- A content is `σ`-finite exactly when the space is covered by countably many sets in `C`
of finite content. -/
theorem isSigmaFinite_iff (μ : AddContent ℝ≥0∞ C) :
    IsSigmaFinite μ ↔
      ∃ s : ℕ → Set Ω, (∀ n, s n ∈ C) ∧ (⋃ n, s n) = Set.univ ∧ ∀ n, μ (s n) < ⊤ := by
  constructor
  · intro hμ
    exact hμ.exists_covering_sequence
  · rintro ⟨s, hsC, hsUnion, hsFinite⟩
    exact ⟨⟨s, hsC, hsUnion, hsFinite⟩⟩

/-- The canonical extension of a finite content on a semiring is finite on that semiring. -/
instance isFinite_extend (hC : IsSetSemiring C) {μ : AddContent ℝ≥0∞ C}
    [IsFinite μ] : IsFinite (μ.extend hC) where
  lt_top := by
    intro s hs
    rw [μ.extend_eq hC hs]
    exact IsFinite.lt_top (μ := μ) hs

/-- The canonical extension of a `σ`-finite content on a semiring is `σ`-finite on that semiring,
with the same covering sequence. -/
instance isSigmaFinite_extend (hC : IsSetSemiring C) {μ : AddContent ℝ≥0∞ C}
    [IsSigmaFinite μ] : IsSigmaFinite (μ.extend hC) where
  exists_covering_sequence := by
    obtain ⟨s, hsC, hsUnion, hsFinite⟩ := IsSigmaFinite.exists_covering_sequence (μ := μ)
    refine ⟨s, hsC, hsUnion, ?_⟩
    intro n
    rw [μ.extend_eq hC (hsC n)]
    exact hsFinite n


variable {μ : AddContent ℝ≥0∞ C}

/-- An extended nonnegative real-valued content satisfies inclusion–exclusion on two members
of a ring of sets. The two disjoint decompositions of `A ∪ B` and `B` have the common
remainder `B \ A`. Reassociating and commuting the resulting sums gives the identity. -/
theorem union_add_inter (hC : IsSetRing C) {A B : Set Ω} (hA : A ∈ C) (hB : B ∈ C) :
    μ (A ∪ B) + μ (A ∩ B) = μ A + μ B := by
  let D := B \ A
  have hD : D ∈ C := hC.sdiff_mem hB hA
  have hInter : A ∩ B ∈ C := hC.inter_mem hA hB
  have h_union_decomp : μ (A ∪ B) = μ A + μ D := by
    -- Rewrite `A ∪ B` as the disjoint union of `A` and `B \ A`.
    calc
      μ (A ∪ B) = μ (A ∪ D) := by
        congr 1
        ext x
        by_cases hxA : x ∈ A
        · simp [D, hxA]
        · simp [D, hxA]
      _ = μ A + μ D := MeasureTheory.addContent_union hC hA hD Set.disjoint_sdiff_right
  have h_right_decomp : μ B = μ (A ∩ B) + μ D := by
    -- Rewrite `B` as the disjoint union of `A ∩ B` and `B \ A`.
    calc
      μ B = μ ((A ∩ B) ∪ D) := by
        congr 1
        ext x
        by_cases hxA : x ∈ A
        · simp [D, hxA]
        · simp [D, hxA]
      _ = μ (A ∩ B) + μ D := by
        refine MeasureTheory.addContent_union hC hInter hD ?_
        rw [Set.disjoint_left]
        intro x hxInter hxD
        exact hxD.2 hxInter.1
  -- Combine the two decompositions and reassociate the `ENNReal` sums.
  calc
    μ (A ∪ B) + μ (A ∩ B) = (μ A + μ D) + μ (A ∩ B) := by rw [h_union_decomp]
    _ = μ A + (μ (A ∩ B) + μ D) := by
      rw [add_assoc, add_comm (μ D) (μ (A ∩ B))]
    _ = μ A + μ B := by rw [h_right_decomp]

/-- For two members `A ⊆ B` of a ring of sets, the extended nonnegative content of `B`
is the sum of the contents of `A` and `B \ A`, by their disjoint union decomposition. -/
theorem eq_add_sdiff_of_subset (hC : IsSetRing C) {A B : Set Ω}
    (hA : A ∈ C) (hB : B ∈ C) (hAB : A ⊆ B) :
    μ B = μ A + μ (B \ A) := by
  have hDiff : B \ A ∈ C := hC.sdiff_mem hB hA
  -- Apply additivity to the disjoint decomposition `B = A ⊔ (B \ A)`.
  simpa only [Set.union_sdiff_self, Set.union_eq_right.mpr hAB] using
    (MeasureTheory.addContent_union hC hA hDiff Set.disjoint_sdiff_right : μ (A ∪ (B \ A)) = _)

/-- The sum over a finite initial segment of a pairwise disjoint sequence in a ring of sets is
bounded by the extended nonnegative content of the full union when it belongs to the ring.
Finite additivity identifies the partial sum with the content of the finite union, which is
contained in the full union. -/
private theorem sum_range_le_iUnion (hC : IsSetRing C) {A : ℕ → Set Ω}
    (hA : ∀ n, A n ∈ C) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hUnion : (⋃ n, A n) ∈ C) (n : ℕ) :
    ∑ i ∈ Finset.range n, μ (A i) ≤ μ (⋃ i, A i) := by
  classical
  have hFiniteUnion_mem : (⋃ i ∈ Finset.range n, A i) ∈ C := by
    exact hC.biUnion_mem (Finset.range n) (fun i _ ↦ hA i)
  have hFiniteUnion_eq :
      μ (⋃ i ∈ Finset.range n, A i) = ∑ i ∈ Finset.range n, μ (A i) := by
    -- The finite union is disjoint because the whole sequence is pairwise disjoint.
    exact MeasureTheory.addContent_biUnion_eq hC
      (fun i _ ↦ hA i)
      (by
        intro i hi j hj hij
        exact hdisj hij)
  have hsubset : (⋃ i ∈ Finset.range n, A i) ⊆ ⋃ i, A i := by
    -- Every point in the finite-stage union already lies in the full union.
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨i, hi, hxi⟩
    exact ⟨i, hxi⟩
  have hmono : μ (⋃ i ∈ Finset.range n, A i) ≤ μ (⋃ i, A i) := by
    exact MeasureTheory.addContent_mono (m := μ) hC.isSetSemiring hFiniteUnion_mem hUnion hsubset
  -- Rewrite the left-hand side by the finite disjoint-union formula.
  rw [hFiniteUnion_eq] at hmono
  exact hmono

/-- For a pairwise disjoint sequence of members of a ring of sets whose union is also a member,
the sum of the extended nonnegative contents is at most the content of the union. -/
theorem tsum_le_iUnion_of_disjoint (hC : IsSetRing C) {A : ℕ → Set Ω}
    (hA : ∀ n, A n ∈ C) (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hUnion : (⋃ n, A n) ∈ C) :
    (∑' n, μ (A n)) ≤ μ (⋃ n, A n) := by
  -- Bound each finite partial sum by the content of the full union.
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  exact sum_range_le_iUnion hC hA hdisj hUnion n

/-- If a measure on the space generated by `A` agrees with the content `m` on `A`, each set
in a sequence of members of `A` with finite content has finite measure. -/
private theorem cover_sets_lt_top_of_agree
    {α : Type u} {A : Set (Set α)} (m : AddContent ℝ≥0∞ A) (s : ℕ → Set α)
    (hs_mem : ∀ n, s n ∈ A) (hs_finite : ∀ n, m (s n) < ∞)
    {μ : @Measure α (MeasurableSpace.generateFrom A)}
    (hμ : ∀ t ∈ A, μ t = m t) :
    ∀ n, μ (s n) < ∞ := by
  intro n
  rw [hμ (s n) (hs_mem n)]
  exact hs_finite n

/-- If a measure on the space generated by `A` agrees with an additive content `m` on every
member of `A`, a countable cover in `A` of finite content gives a finite spanning sequence for the
measure inside `A`, with the specified cover as its underlying sequence. -/
@[expose] def finiteSpanningSetsIn_of_agree
    {α : Type u} {A : Set (Set α)} (m : AddContent ℝ≥0∞ A)
    (s : ℕ → Set α) (hs_mem : ∀ n, s n ∈ A) (hs_finite : ∀ n, m (s n) < ∞)
    (hs_spanning : (⋃ n, s n) = Set.univ)
    {μ : @Measure α (MeasurableSpace.generateFrom A)} (hμ : ∀ t ∈ A, μ t = m t) :
    μ.FiniteSpanningSetsIn A :=
  .mk s hs_mem (by exact cover_sets_lt_top_of_agree m s hs_mem hs_finite hμ) hs_spanning

/-- A measure on the space generated by `A` is sigma-finite if it agrees with an additive
content `m` on every member of `A` and a countable cover in `A` has finite content on each set. -/
theorem sigmaFinite_of_agree
    {α : Type u} {A : Set (Set α)} (m : AddContent ℝ≥0∞ A)
    (s : ℕ → Set α) (hs_mem : ∀ n, s n ∈ A) (hs_finite : ∀ n, m (s n) < ∞)
    (hs_spanning : (⋃ n, s n) = Set.univ)
    {μ : @Measure α (MeasurableSpace.generateFrom A)} (hμ : ∀ t ∈ A, μ t = m t) :
    SigmaFinite μ :=
  (finiteSpanningSetsIn_of_agree m s hs_mem hs_finite hs_spanning hμ).sigmaFinite

/-- Two measures on the space generated by a set semiring coincide if both agree with the same
content on the semiring and the space has a countable cover by semiring members of finite content.
The cover gives finite spanning sets for extensionality on the generating π-system. -/
theorem eq_of_agree_on_semiring
    {α : Type u} {A : Set (Set α)} (hA : IsSetSemiring A) (m : AddContent ℝ≥0∞ A)
    (s : ℕ → Set α) (hs_mem : ∀ n, s n ∈ A) (hs_finite : ∀ n, m (s n) < ∞)
    (hs_spanning : (⋃ n, s n) = Set.univ)
    {μ ν : @Measure α (MeasurableSpace.generateFrom A)}
    (hμ : ∀ t ∈ A, μ t = m t) (hν : ∀ t ∈ A, ν t = m t) :
    μ = ν := by
  let hμ_span : μ.FiniteSpanningSetsIn A :=
    finiteSpanningSetsIn_of_agree m s hs_mem hs_finite hs_spanning hμ
  exact hμ_span.ext rfl hA.isPiSystem fun t ht ↦ by rw [hμ t ht, hν t ht]

/-- Carathéodory's extension theorem for a sigma-subadditive additive content `m` on a ring
of sets `A`. If the space has a countable cover by members of `A` of finite content, there
is a unique measure on the generated measurable space agreeing with `m` on `A`. The cover
also makes every agreeing measure sigma-finite. -/
theorem existsUnique_measure_of_sigmaSubadditive
    {α : Type u} {A : Set (Set α)} (hA : IsSetRing A) (m : AddContent ℝ≥0∞ A)
    (hm_sigma : m.IsSigmaSubadditive)
    (s : ℕ → Set α) (hs_mem : ∀ n, s n ∈ A) (hs_finite : ∀ n, m (s n) < ∞)
    (hs_spanning : (⋃ n, s n) = Set.univ) :
    ∃! μ : @Measure α (MeasurableSpace.generateFrom A), ∀ t ∈ A, μ t = m t := by
  let μ0 : @Measure α (MeasurableSpace.generateFrom A) :=
    m.measure (mα := MeasurableSpace.generateFrom A) hA.isSetSemiring le_rfl hm_sigma
  have hμ0 : ∀ t ∈ A, μ0 t = m t := by
    intro t ht
    simpa [μ0] using
      AddContent.measure_eq (mα := MeasurableSpace.generateFrom A) m hA.isSetSemiring rfl hm_sigma ht
  refine ⟨μ0, hμ0, ?_⟩
  intro ν hν
  exact eq_of_agree_on_semiring hA.isSetSemiring m s hs_mem hs_finite hs_spanning hν hμ0

/-- A sigma-subadditive additive content `m` on a set semiring `A` extends uniquely to a
sigma-finite measure on the generated sigma-algebra if a countable cover by members of `A`
has finite content on each set. The Carathéodory extension agrees with `m` on `A`, and the
cover supplies its sigma-finiteness and supports uniqueness on the generating π-system. -/
theorem existsUnique_sigmaFinite_measure_of_sigmaSubadditive
    {α : Type u} {A : Set (Set α)} (hA : IsSetSemiring A) (m : AddContent ℝ≥0∞ A)
    (hm_sigma : m.IsSigmaSubadditive)
    (s : ℕ → Set α) (hs_mem : ∀ n, s n ∈ A) (hs_finite : ∀ n, m (s n) < ∞)
    (hs_spanning : (⋃ n, s n) = Set.univ) :
    ∃! μ : @Measure α (MeasurableSpace.generateFrom A),
      (∀ t ∈ A, μ t = m t) ∧ SigmaFinite μ := by
  let μ0 : @Measure α (MeasurableSpace.generateFrom A) :=
    m.measure (mα := MeasurableSpace.generateFrom A) hA le_rfl hm_sigma
  have hμ0 : ∀ t ∈ A, μ0 t = m t := by
    intro t ht
    simpa [μ0] using
      AddContent.measure_eq (mα := MeasurableSpace.generateFrom A) m hA rfl hm_sigma ht
  refine ⟨μ0, ⟨hμ0, sigmaFinite_of_agree m s hs_mem hs_finite hs_spanning hμ0⟩, ?_⟩
  intro ν hν
  exact eq_of_agree_on_semiring hA m s hs_mem hs_finite hs_spanning hν.1 hμ0

section

open Set Finset
open scoped BigOperators

variable {ι : Type*}

/-- Union with a fixed set distributes over a finite union indexed by a nonempty finset. -/
private theorem union_biUnion_eq_biUnion_union [DecidableEq ι] {a : ι} {t : Finset ι} (ht : t.Nonempty)
    (A : ι → Set Ω) :
    A a ∪ ⋃ i ∈ t, A i = ⋃ i ∈ t, A a ∪ A i := by
  -- A witness from `t` supplies the index needed when the point already lies in `A a`.
  rcases ht with ⟨i, hi⟩
  ext x
  constructor
  · intro hx
    simp only [Set.mem_union, Set.mem_iUnion] at hx ⊢
    rcases hx with hxa | hx
    · exact ⟨i, hi, Or.inl hxa⟩
    · rcases hx with ⟨j, hj, hxj⟩
      exact ⟨j, hj, Or.inr hxj⟩
  · intro hx
    simp only [Set.mem_union, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨j, hj, hxa | hxj⟩
    · exact Or.inl hxa
    · exact Or.inr ⟨j, hj, hxj⟩

variable [DecidableEq ι]

/-- For two members of a ring of sets with finite union content, the real contents of the
union and intersection add up to the sum of their real contents. -/
theorem toReal_union_add_inter (hC : IsSetRing C) (μ : AddContent ℝ≥0∞ C)
    {A B : Set Ω} (hA : A ∈ C) (hB : B ∈ C) (hfinite : μ (A ∪ B) < ⊤) :
    ENNReal.toReal (μ (A ∪ B)) + ENNReal.toReal (μ (A ∩ B)) =
      ENNReal.toReal (μ A) + ENNReal.toReal (μ B) := by
  have h_add := MeasureTheory.AddContent.union_add_inter (μ := μ) hC hA hB
  have hAfinite : μ A < ⊤ := by
    refine lt_of_le_of_lt ?_ hfinite
    exact MeasureTheory.addContent_mono hC.isSetSemiring hA (hC.union_mem hA hB) subset_union_left
  have hBfinite : μ B < ⊤ := by
    refine lt_of_le_of_lt ?_ hfinite
    exact MeasureTheory.addContent_mono hC.isSetSemiring hB (hC.union_mem hA hB) subset_union_right
  have hInterfinite : μ (A ∩ B) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfinite
    exact MeasureTheory.addContent_mono hC.isSetSemiring (hC.inter_mem hA hB)
      (hC.union_mem hA hB) (by
        intro x hx
        exact Or.inl hx.1)
  -- Then `toReal` turns the additive identity in `ℝ≥0∞` into the desired real equality.
  simpa [ENNReal.toReal_add, ne_of_lt hfinite, ne_of_lt hInterfinite, ne_of_lt hAfinite,
    ne_of_lt hBfinite] using congrArg ENNReal.toReal h_add

/-- A powerset sum splits into the empty-subset summand and the sum over nonempty subsets. -/
private theorem sum_powerset_eq_empty_add_sum_filter_nonempty (t : Finset ι) (F : Finset ι → ℝ) :
    ∑ S ∈ t.powerset, F S = F ∅ + ∑ S ∈ t.powerset.filter Finset.Nonempty, F S := by
  -- Split the powerset into the nonempty subsets and the complementary singleton `{∅}`.
  have hfilter : t.powerset.filter (fun S : Finset ι ↦ ¬ S.Nonempty) = {∅} := by
    ext S
    constructor
    · intro hS
      have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hS).2
      simp [hEmpty]
    · intro hS
      have hEmpty : S = ∅ := by simpa using hS
      subst hEmpty
      simp
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (s := t.powerset) (p := Finset.Nonempty) (f := F)
  rw [hfilter] at hsplit
  simpa [add_comm] using hsplit.symm

/-- After inserting a fresh index, the nonempty-subset sum splits into the old nonempty-subset
sum and the sum over old subsets with the fresh index adjoined. -/
private theorem sum_filter_nonempty_powerset_insert {a : ι} {t : Finset ι} (ha : a ∉ t)
    (F : Finset ι → ℝ) :
    ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty, F S =
      ∑ S ∈ t.powerset.filter Finset.Nonempty, F S + ∑ S ∈ t.powerset, F (insert a S) := by
  -- Use the built-in powerset split with the indicatorized summand `if Nonempty then F else 0`.
  have hsplit :=
    Finset.sum_powerset_insert ha (fun S : Finset ι ↦ if S.Nonempty then F S else 0)
  simpa [Finset.sum_filter] using hsplit

/-- Inserting a fresh index into an alternating intersection sum adds its singleton contribution
and subtracts the old sum with each set intersected with the new set. -/
private theorem alternating_sum_biInter_insert (μ : AddContent ℝ≥0∞ C) {a : ι} {t : Finset ι}
    (ha : a ∉ t) (A : ι → Set Ω) :
    ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
      (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i)) =
      ENNReal.toReal (μ (A a))
        + ∑ S ∈ t.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i))
        - ∑ S ∈ t.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i ∩ A a)) := by
  -- Separate the subsets by whether they contain the new index.
  have hsplit :=
    (show ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
        ((-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i))) =
      ∑ S ∈ t.powerset.filter Finset.Nonempty,
        ((-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i))) +
      ∑ S ∈ t.powerset,
        ((-1 : ℝ) ^ ((insert a S).card + 1) * ENNReal.toReal (μ (⋂ i ∈ insert a S, A i))) from
      sum_filter_nonempty_powerset_insert (ha := ha)
        (F := fun S ↦ (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i))))
  have hInserted :
      ∑ S ∈ t.powerset,
          (-1 : ℝ) ^ ((insert a S).card + 1) * ENNReal.toReal (μ (⋂ i ∈ insert a S, A i)) =
        ENNReal.toReal (μ (A a))
          - ∑ S ∈ t.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i ∩ A a)) := by
    have hcongr :
        ∑ S ∈ t.powerset,
            (-1 : ℝ) ^ ((insert a S).card + 1) * ENNReal.toReal (μ (⋂ i ∈ insert a S, A i)) =
          ∑ S ∈ t.powerset,
            (-1 : ℝ) ^ (S.card + 2) * ENNReal.toReal (μ (A a ∩ ⋂ i ∈ S, A i)) := by
      -- Every subset of `t` avoids `a`, so `card` and `biInter` rewrite through `insert`.
      apply Finset.sum_congr rfl
      intro S hS
      have hSa : a ∉ S := Finset.notMem_of_mem_powerset_of_notMem hS ha
      rw [Finset.card_insert_of_notMem hSa, Finset.set_biInter_insert]
    rw [hcongr, sum_powerset_eq_empty_add_sum_filter_nonempty, sub_eq_add_neg]
    congr 1
    · simp
    · calc
        ∑ S ∈ t.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 2) * ENNReal.toReal (μ (A a ∩ ⋂ i ∈ S, A i)) =
          ∑ S ∈ t.powerset.filter Finset.Nonempty,
            -(((-1 : ℝ) ^ (S.card + 1)) * ENNReal.toReal (μ (⋂ i ∈ S, A i ∩ A a))) := by
              apply Finset.sum_congr rfl
              intro S hS
              have hSnonempty : S.Nonempty := (Finset.mem_filter.mp hS).2
              have hInter : (⋂ i ∈ S, A i) ∩ A a = ⋂ i ∈ S, A i ∩ A a :=
                (Set.biInter_inter hSnonempty.to_set A (A a)).symm
              rw [Set.inter_comm (A a), hInter, pow_succ]
              ring
        _ = - ∑ S ∈ t.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i ∩ A a)) := by
              exact Finset.sum_neg_distrib
                  (s := t.powerset.filter Finset.Nonempty)
                  (f := fun S ↦
                    (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i ∩ A a)))
  calc
    ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i)) =
      ∑ S ∈ t.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i)) +
      (ENNReal.toReal (μ (A a)) -
        ∑ S ∈ t.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i ∩ A a))) := by
            rw [hsplit, hInserted]
    _ = ENNReal.toReal (μ (A a))
          + ∑ S ∈ t.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i))
          - ∑ S ∈ t.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i ∩ A a)) := by
            ring

/-- Inserting a fresh index into an alternating union sum adds its singleton contribution
and subtracts the old sum with the new set adjoined to each set by union. -/
private theorem alternating_sum_biUnion_insert (μ : AddContent ℝ≥0∞ C) {a : ι} {t : Finset ι}
    (ha : a ∉ t) (A : ι → Set Ω) :
    ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
      (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i)) =
      ENNReal.toReal (μ (A a))
        + ∑ S ∈ t.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i))
        - ∑ S ∈ t.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A a ∪ A i)) := by
  -- Separate the subsets by whether they contain the new index.
  have hsplit :=
    (show ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
        ((-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i))) =
      ∑ S ∈ t.powerset.filter Finset.Nonempty,
        ((-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i))) +
      ∑ S ∈ t.powerset,
        ((-1 : ℝ) ^ ((insert a S).card + 1) * ENNReal.toReal (μ (⋃ i ∈ insert a S, A i))) from
      sum_filter_nonempty_powerset_insert (ha := ha)
        (F := fun S ↦ (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i))))
  have hInserted :
      ∑ S ∈ t.powerset,
          (-1 : ℝ) ^ ((insert a S).card + 1) * ENNReal.toReal (μ (⋃ i ∈ insert a S, A i)) =
        ENNReal.toReal (μ (A a))
          - ∑ S ∈ t.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A a ∪ A i)) := by
    have hcongr :
        ∑ S ∈ t.powerset,
            (-1 : ℝ) ^ ((insert a S).card + 1) * ENNReal.toReal (μ (⋃ i ∈ insert a S, A i)) =
          ∑ S ∈ t.powerset,
            (-1 : ℝ) ^ (S.card + 2) * ENNReal.toReal (μ (A a ∪ ⋃ i ∈ S, A i)) := by
      -- The inserted branch contributes `A a` together with the old finite union.
      apply Finset.sum_congr rfl
      intro S hS
      have hSa : a ∉ S := Finset.notMem_of_mem_powerset_of_notMem hS ha
      rw [Finset.card_insert_of_notMem hSa, Finset.set_biUnion_insert]
    rw [hcongr, sum_powerset_eq_empty_add_sum_filter_nonempty, sub_eq_add_neg]
    congr 1
    · simp
    · calc
        ∑ S ∈ t.powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 2) * ENNReal.toReal (μ (A a ∪ ⋃ i ∈ S, A i)) =
          ∑ S ∈ t.powerset.filter Finset.Nonempty,
            -(((-1 : ℝ) ^ (S.card + 1)) * ENNReal.toReal (μ (⋃ i ∈ S, A a ∪ A i))) := by
              apply Finset.sum_congr rfl
              intro S hS
              have hSnonempty : S.Nonempty := (Finset.mem_filter.mp hS).2
              rw [union_biUnion_eq_biUnion_union (ht := hSnonempty) (A := A), pow_succ]
              ring
        _ = - ∑ S ∈ t.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A a ∪ A i)) := by
              exact Finset.sum_neg_distrib
                  (s := t.powerset.filter Finset.Nonempty)
                  (f := fun S ↦
                    (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A a ∪ A i)))
  calc
    ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i)) =
      ∑ S ∈ t.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i)) +
      (ENNReal.toReal (μ (A a)) -
        ∑ S ∈ t.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A a ∪ A i))) := by
            rw [hsplit, hInserted]
    _ = ENNReal.toReal (μ (A a))
          + ∑ S ∈ t.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i))
          - ∑ S ∈ t.powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A a ∪ A i)) := by
            ring

/-- For a finset-indexed family in a ring of sets whose union has finite content, the real
content of the union is the alternating sum of the real contents of nonempty subfamily
intersections. -/
theorem toReal_biUnion_eq_sum_powerset_biInter (hC : IsSetRing C) (μ : AddContent ℝ≥0∞ C)
    (t : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ t, A i ∈ C)
    (hfinite : μ (⋃ i ∈ t, A i) < ⊤) :
    ENNReal.toReal (μ (⋃ i ∈ t, A i)) =
      ∑ S ∈ t.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i)) := by
  -- Quantify over the family before induction so the transformed family
  -- `i ↦ A i ∩ A a` can reuse the induction hypothesis.
  revert A hA hfinite
  refine Finset.induction_on t ?_ ?_
  · intro A hA hfinite
    -- The empty family contributes no nonempty subsets.
    have hfilter : (∅ : Finset ι).powerset.filter Finset.Nonempty = ∅ := by
      simp [Finset.powerset_empty]
    rw [hfilter]
    simp
  · intro a t ha ih A hA hfinite
    have hAa : A a ∈ C := hA a (by simp)
    have hAt : ∀ i ∈ t, A i ∈ C := by
      intro i hi
      exact hA i (by simp [hi])
    have hUnion_mem : (⋃ i ∈ t, A i) ∈ C := hC.biUnion_mem t hAt
    have hFull_mem : (⋃ i ∈ insert a t, A i) ∈ C := hC.biUnion_mem (insert a t) hA
    have hfinite_t : μ (⋃ i ∈ t, A i) < ⊤ := by
      -- The smaller finite union is contained in the full union over `insert a t`.
      refine lt_of_le_of_lt ?_ hfinite
      exact MeasureTheory.addContent_mono hC.isSetSemiring hUnion_mem hFull_mem (by
        intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        rcases hx with ⟨i, hi, hxi⟩
        exact ⟨i, by simp [hi], hxi⟩)
    have hInterUnion_eq : A a ∩ ⋃ i ∈ t, A i = ⋃ i ∈ t, A i ∩ A a := by
      rw [Set.inter_comm, Set.iUnion₂_inter (fun (i : ι) (_ : i ∈ t) ↦ A i)]
    have hfinite_inter : μ (⋃ i ∈ t, A i ∩ A a) < ⊤ := by
      -- This transformed union is contained in the full union because it lies inside `A a`.
      have haux : μ (A a ∩ ⋃ i ∈ t, A i) < ⊤ := by
        refine lt_of_le_of_lt ?_ hfinite
        exact MeasureTheory.addContent_mono hC.isSetSemiring (hC.inter_mem hAa hUnion_mem) hFull_mem
          (by
            intro x hx
            simp only [Set.mem_inter_iff, Set.mem_iUnion] at hx ⊢
            exact ⟨a, by simp, hx.1⟩)
      rwa [hInterUnion_eq] at haux
    have hbinary :
        ENNReal.toReal (μ (⋃ i ∈ insert a t, A i)) =
          ENNReal.toReal (μ (A a)) + ENNReal.toReal (μ (⋃ i ∈ t, A i))
            - ENNReal.toReal (μ (⋃ i ∈ t, A i ∩ A a)) := by
      -- Apply the binary identity to `A a` and the old finite union.
      have hfinite_union : μ (A a ∪ ⋃ i ∈ t, A i) < ⊤ := by
        simpa [Finset.set_biUnion_insert] using hfinite
      have hbin := toReal_union_add_inter hC μ hAa hUnion_mem hfinite_union
      have hbin' :
          ENNReal.toReal (μ (⋃ i ∈ insert a t, A i))
            + ENNReal.toReal (μ (⋃ i ∈ t, A i ∩ A a)) =
            ENNReal.toReal (μ (A a)) + ENNReal.toReal (μ (⋃ i ∈ t, A i)) := by
        simpa [Finset.set_biUnion_insert, hInterUnion_eq] using hbin
      linarith
    have hInterA : ∀ i ∈ t, A i ∩ A a ∈ C := by
      intro i hi
      exact hC.inter_mem (hAt i hi) hAa
    calc
      ENNReal.toReal (μ (⋃ i ∈ insert a t, A i)) =
        ENNReal.toReal (μ (A a)) + ENNReal.toReal (μ (⋃ i ∈ t, A i))
          - ENNReal.toReal (μ (⋃ i ∈ t, A i ∩ A a)) := hbinary
      _ = ENNReal.toReal (μ (A a))
            + (∑ S ∈ t.powerset.filter Finset.Nonempty,
                (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i)))
            - (∑ S ∈ t.powerset.filter Finset.Nonempty,
                (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i ∩ A a))) := by
              rw [ih A hAt hfinite_t, ih (fun i ↦ A i ∩ A a) hInterA hfinite_inter]
      _ = ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i)) := by
              symm
              exact alternating_sum_biInter_insert (μ := μ) (ha := ha) (A := A)

/-- For a nonempty finset-indexed family in a ring of sets whose union has finite content, the
real content of the intersection is the alternating sum of the real contents of nonempty
subfamily unions. -/
theorem toReal_biInter_eq_sum_powerset_biUnion (hC : IsSetRing C) (μ : AddContent ℝ≥0∞ C)
    (t : Finset ι) (ht : t.Nonempty) (A : ι → Set Ω) (hA : ∀ i ∈ t, A i ∈ C)
    (hfinite : μ (⋃ i ∈ t, A i) < ⊤) :
    ENNReal.toReal (μ (⋂ i ∈ t, A i)) =
      ∑ S ∈ t.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i)) := by
  -- Carry the family parameter through the nonempty induction so the
  -- transformed family `i ↦ A a ∪ A i` remains inside the induction hypothesis.
  revert A hA hfinite
  refine Finset.Nonempty.cons_induction ?_ ?_ ht
  · intro a A hA hfinite
    -- The singleton case has exactly one nonempty subset.
    have hfilter : ({a} : Finset ι).powerset.filter Finset.Nonempty = {{a}} := by
      ext S
      constructor
      · intro hS
        rcases Finset.mem_filter.mp hS with ⟨hpow, hne⟩
        have hsub : S ⊆ ({a} : Finset ι) := Finset.mem_powerset.mp hpow
        have hcases := Finset.subset_singleton_iff.mp hsub
        rcases hcases with rfl | rfl
        · cases hne.ne_empty rfl
        · simp
      · intro hS
        have hEq : S = {a} := by simpa using hS
        subst hEq
        simp
    rw [hfilter]
    simp
  · intro a t ha ht ih A hA hfinite
    have hAinsert : ∀ i ∈ insert a t, A i ∈ C := by
      simpa [Finset.cons_eq_insert, ha] using hA
    have hfiniteInsert : μ (⋃ i ∈ insert a t, A i) < ⊤ := by
      simpa [Finset.cons_eq_insert, ha] using hfinite
    have hAa : A a ∈ C := hAinsert a (by simp)
    have hAt : ∀ i ∈ t, A i ∈ C := by
      intro i hi
      exact hAinsert i (by simp [hi])
    have hInter_mem : (⋂ i ∈ t, A i) ∈ C := hC.biInter_mem t ht hAt
    have hFull_mem : (⋃ i ∈ insert a t, A i) ∈ C := hC.biUnion_mem (insert a t) hAinsert
    have hfinite_t : μ (⋃ i ∈ t, A i) < ⊤ := by
      -- The old union is contained in the enlarged union.
      refine lt_of_le_of_lt ?_ hfiniteInsert
      exact MeasureTheory.addContent_mono hC.isSetSemiring (hC.biUnion_mem t hAt) hFull_mem (by
        intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        rcases hx with ⟨i, hi, hxi⟩
        exact ⟨i, by simp [hi], hxi⟩)
    have hfinite_inter : μ (A a ∪ ⋂ i ∈ t, A i) < ⊤ := by
      -- The auxiliary binary union is still contained in the enlarged finite union.
      refine lt_of_le_of_lt ?_ hfiniteInsert
      exact MeasureTheory.addContent_mono hC.isSetSemiring (hC.union_mem hAa hInter_mem) hFull_mem
        (by
          intro x hx
          simp only [Set.mem_union, Set.mem_iInter, Set.mem_iUnion] at hx ⊢
          rcases hx with hxa | hxI
          · exact ⟨a, by simp, hxa⟩
          · rcases ht with ⟨i, hi⟩
            exact ⟨i, by simp [hi], hxI i hi⟩)
    have hbinary :
        ENNReal.toReal (μ (⋂ i ∈ insert a t, A i)) =
          ENNReal.toReal (μ (A a)) + ENNReal.toReal (μ (⋂ i ∈ t, A i))
            - ENNReal.toReal (μ (⋂ i ∈ t, A a ∪ A i)) := by
      -- Apply the binary identity to `A a` and the old finite intersection.
      have hbin := toReal_union_add_inter hC μ hAa hInter_mem hfinite_inter
      have hbin' :
          ENNReal.toReal (μ (⋂ i ∈ insert a t, A i))
            + ENNReal.toReal (μ (A a ∪ ⋂ i ∈ t, A i)) =
            ENNReal.toReal (μ (A a)) + ENNReal.toReal (μ (⋂ i ∈ t, A i)) := by
        simpa [Finset.set_biInter_insert, add_comm] using hbin
      rw [Set.union_iInter₂ (A a) (fun (i : ι) (_ : i ∈ t) ↦ A i)] at hbin'
      linarith
    have hUnionA : ∀ i ∈ t, A a ∪ A i ∈ C := by
      intro i hi
      exact hC.union_mem hAa (hAt i hi)
    have hfinite_unionA : μ (⋃ i ∈ t, A a ∪ A i) < ⊤ := by
      -- The transformed union is exactly the enlarged finite union.
      have hEq : ⋃ i ∈ t, A a ∪ A i = A a ∪ ⋃ i ∈ t, A i := by
        symm
        exact union_biUnion_eq_biUnion_union (ht := ht) (A := A)
      rw [hEq]
      simpa [Finset.set_biUnion_insert] using hfiniteInsert
    have hcalc :
        ENNReal.toReal (μ (⋂ i ∈ insert a t, A i)) =
          ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i)) := by
      calc
        ENNReal.toReal (μ (⋂ i ∈ insert a t, A i)) =
          ENNReal.toReal (μ (A a)) + ENNReal.toReal (μ (⋂ i ∈ t, A i))
            - ENNReal.toReal (μ (⋂ i ∈ t, A a ∪ A i)) := hbinary
        _ = ENNReal.toReal (μ (A a))
              + (∑ S ∈ t.powerset.filter Finset.Nonempty,
                  (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i)))
              - (∑ S ∈ t.powerset.filter Finset.Nonempty,
                  (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A a ∪ A i))) := by
                rw [ih A hAt hfinite_t, ih (fun i ↦ A a ∪ A i) hUnionA hfinite_unionA]
        _ = ∑ S ∈ (insert a t).powerset.filter Finset.Nonempty,
              (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i)) := by
                symm
                exact alternating_sum_biUnion_insert (μ := μ) (ha := ha) (A := A)
    simpa [Finset.cons_eq_insert, ha] using hcalc

/-- For a family indexed by `Fin n` in a ring of sets whose union has finite content, the real
content of the union is the inclusion-exclusion alternating sum of the real contents of
intersections over nonempty subsets of indices. -/
theorem toReal_iUnion_eq_sum_powerset_biInter (hC : IsSetRing C) (μ : AddContent ℝ≥0∞ C)
    {n : ℕ} (A : Fin n → Set Ω) (hA : ∀ i, A i ∈ C) (hμfinite : μ (⋃ i, A i) < ⊤) :
    ENNReal.toReal (μ (⋃ i, A i)) =
      Finset.sum (univ.powerset.filter (fun S : Finset (Fin n) ↦ 0 < S.card))
        (fun S ↦ (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋂ i ∈ S, A i))) := by
  -- Specialize the finite-set helper to the full index set `Fin n`.
  simpa [Finset.card_pos] using
    toReal_biUnion_eq_sum_powerset_biInter (hC := hC) (μ := μ) (t := (univ : Finset (Fin n)))
      (A := A) (hA := fun i _ ↦ hA i) (hfinite := by simpa using hμfinite)

/-- For a family indexed by `Fin n` with `0 < n` in a ring of sets whose union has finite
content, the real content of the intersection is the inclusion-exclusion alternating sum of
the real contents of unions over nonempty subsets of indices. -/
theorem toReal_iInter_eq_sum_powerset_biUnion (hC : IsSetRing C) (μ : AddContent ℝ≥0∞ C)
    {n : ℕ} (hn : 0 < n) (A : Fin n → Set Ω) (hA : ∀ i, A i ∈ C) (hμfinite : μ (⋃ i, A i) < ⊤) :
    ENNReal.toReal (μ (⋂ i, A i)) =
      Finset.sum (univ.powerset.filter (fun S : Finset (Fin n) ↦ 0 < S.card))
        (fun S ↦ (-1 : ℝ) ^ (S.card + 1) * ENNReal.toReal (μ (⋃ i ∈ S, A i))) := by
  -- Specialize the nonempty finite-set helper to `Fin n`, using `hn` to witness nonemptiness.
  have hnonempty : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, by simp⟩
  simpa [Finset.card_pos] using
    toReal_biInter_eq_sum_powerset_biUnion (hC := hC) (μ := μ)
      (t := (univ : Finset (Fin n))) (ht := hnonempty) (A := A)
      (hA := fun i _ ↦ hA i) (hfinite := by simpa using hμfinite)

end

end MeasureTheory.AddContent
