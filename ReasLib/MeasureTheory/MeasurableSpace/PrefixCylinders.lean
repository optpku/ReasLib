/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.Tactic.Push

/-!
# Prefix cylinders in sequence spaces

A positive-length prefix cylinder specifies an initial word, and the zero
level consists of the empty set. These cylinders agree with finite-coordinate
cylinders on singletons and are measurable when the alphabet has measurable
singletons. Over a finite nonempty alphabet they form a semiring of sets.
With two distinct symbols, the union of their one-letter cylinders fails to
belong to the family, so the family fails to be a ring.
-/

@[expose] public section

open Set MeasureTheory MeasurableSpace
open scoped MeasureTheory

universe u

/-- The union `A = ⋃ n, A_n` of the prefix-cylinder levels, where
`A₀ = {∅}` and `A_{n+1}` consists of the cylinders determined by the first
`n + 1` coordinates. -/
def MeasureTheory.prefixCylinderFamily (E : Type u) : Set (Set (ℕ → E)) :=
  {s : Set (ℕ → E) |
    s = ∅ ∨
      ∃ n : ℕ, ∃ x : Fin (n + 1) → E, s = {ω | ∀ i : Fin (n + 1), ω i = x i}}

/-- The level of prefix cylinders is `{∅}` at zero and consists of cylinders fixing a word of length `n + 1` at level `n + 1`. -/
def MeasureTheory.prefixCylinderLevel (E : Type u) : ℕ → Set (Set (ℕ → E))
  | 0 => ({∅} : Set (Set (ℕ → E)))
  | n + 1 => {s : Set (ℕ → E) | ∃ x : Fin (n + 1) → E, s = {ω | ∀ i : Fin (n + 1), ω i = x i}}

/-- A set belongs to the zero prefix-cylinder level exactly when it is empty. -/
@[simp] lemma MeasureTheory.mem_prefixCylinderLevel_zero_iff {E : Type u} {s : Set (ℕ → E)} :
    s ∈ MeasureTheory.prefixCylinderLevel E 0 ↔ s = ∅ := by
  simp [MeasureTheory.prefixCylinderLevel]

/-- For `n + 1`, membership in `A_{n+1}` means being the cylinder determined by
some prefix of length `n + 1`. -/
lemma MeasureTheory.mem_prefixCylinderLevel_succ_iff {E : Type u} {n : ℕ} {s : Set (ℕ → E)} :
    s ∈ MeasureTheory.prefixCylinderLevel E (n + 1) ↔
      ∃ x : Fin (n + 1) → E, s = {ω | ∀ i : Fin (n + 1), ω i = x i} := by
  rfl

/-- The family of prefix cylinders with the empty set is the union of its levels. -/
lemma MeasureTheory.prefixCylinderFamily_eq_iUnion_level (E : Type u) :
    MeasureTheory.prefixCylinderFamily E = ⋃ n, MeasureTheory.prefixCylinderLevel E n := by
  ext s
  constructor
  · intro hs
    rcases hs with rfl | ⟨n, x, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨0, by simp [MeasureTheory.prefixCylinderLevel]⟩
    · exact Set.mem_iUnion.mpr ⟨n + 1, by exact ⟨x, rfl⟩⟩
  · intro hs
    rcases Set.mem_iUnion.mp hs with ⟨n, hn⟩
    cases n with
    | zero =>
        left
        simpa [MeasureTheory.prefixCylinderLevel] using hn
    | succ n =>
        right
        exact ⟨n, by simpa [MeasureTheory.prefixCylinderLevel] using hn⟩

/-- A set belongs to the prefix-cylinder family exactly when it belongs to some level,
with the empty set at level zero and positive-length prefix cylinders at successor levels. -/
theorem MeasureTheory.mem_prefixCylinderFamily_iff {E : Type u} {s : Set (ℕ → E)} :
    s ∈ prefixCylinderFamily E ↔ ∃ n : ℕ, s ∈ prefixCylinderLevel E n := by
  rw [prefixCylinderFamily_eq_iUnion_level, Set.mem_iUnion]

/-- Encode a finite prefix `x : Fin n → E` as a word on
`Finset.range n`. -/
private def MeasureTheory.initialWord {E : Type u} {n : ℕ} (x : Fin n → E) : ∀ _ : Finset.range n, E :=
  fun i ↦ x ⟨i, Finset.mem_range.mp i.2⟩

/-- Read a word on `Finset.range n` back as a prefix
indexed by `Fin n`. -/
private def MeasureTheory.prefixWord {E : Type u} {n : ℕ} (z : ∀ _ : Finset.range n, E) : Fin n → E :=
  fun i ↦ z ⟨i, Finset.mem_range.mpr i.2⟩

/-- Encoding the decoded word returns the original
word on `Finset.range n`. -/
private theorem MeasureTheory.initialWord_prefixWord {E : Type u} {n : ℕ} (z : ∀ _ : Finset.range n, E) :
    MeasureTheory.initialWord (MeasureTheory.prefixWord z) = z := by
  -- Both descriptions evaluate to the same coordinate on `Finset.range n`.
  ext i
  simp [MeasureTheory.initialWord, MeasureTheory.prefixWord]

/-- The cylinder fixing the prefix `x : Fin n → E` has a singleton base over
`Finset.range n` given by the same word. -/
theorem MeasureTheory.prefix_eq_cylinder_singleton {E : Type u} {n : ℕ} (x : Fin n → E) :
    {ω : ℕ → E | ∀ i : Fin n, ω i = x i} =
      cylinder (α := fun _ : ℕ ↦ E) (Finset.range n)
        {fun i : Finset.range n ↦ x ⟨i, Finset.mem_range.mp i.2⟩} := by
  -- Rewrite membership in the cylinder as agreement of the restricted word.
  ext ω
  rw [mem_cylinder, Set.mem_singleton_iff]
  constructor
  · intro h
    ext i
    exact h ⟨i, Finset.mem_range.mp i.2⟩
  · intro h i
    exact congr_fun h ⟨i, Finset.mem_range.mpr i.2⟩

/-- If the alphabet has measurable singletons, the empty set and every positive-length
prefix cylinder belong to the family of measurable cylinders. -/
theorem MeasureTheory.prefixCylinderFamily_subset_measurableCylinders {E : Type u}
    [MeasurableSpace E] [MeasurableSingletonClass E] :
    prefixCylinderFamily E ⊆ measurableCylinders (fun _ : ℕ ↦ E) := by
  intro s hs
  rcases hs with rfl | ⟨n, x, rfl⟩
  · exact empty_mem_measurableCylinders (fun _ : ℕ ↦ E)
  · rw [prefix_eq_cylinder_singleton x]
    exact cylinder_mem_measurableCylinders _ _ (MeasurableSet.singleton _)

/-- Every singleton cylinder on the first `k > 0`
coordinates belongs to `MeasureTheory.prefixCylinderFamily E`. -/
private theorem MeasureTheory.cylinder_singleton_mem_prefixCylinderFamily {E : Type u} {k : ℕ}
    (hk : 0 < k) (z : ∀ _ : Finset.range k, E) :
    cylinder (Finset.range k) ({z} : Set (∀ _ : Finset.range k, E)) ∈ MeasureTheory.prefixCylinderFamily E := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  -- Decode the word to the textbook `Fin (n + 1)`-indexed prefix.
  right
  refine ⟨n, MeasureTheory.prefixWord z, ?_⟩
  have h := (MeasureTheory.prefix_eq_cylinder_singleton (MeasureTheory.prefixWord z)).symm
  change cylinder (α := fun _ : ℕ ↦ E) (Finset.range (n + 1))
    {MeasureTheory.initialWord (MeasureTheory.prefixWord z)} =
    {ω | ∀ i : Fin (n + 1), ω i = MeasureTheory.prefixWord z i} at h
  simpa only [MeasureTheory.initialWord_prefixWord] using h

/-- A cylinder with finite base set is the union of the
corresponding singleton cylinders. -/
private theorem MeasureTheory.cylinder_finset_eq_sUnion_singletons {ι : Type*} {α : ι → Type*}
    (s : Finset ι) (S : Finset (∀ i : s, α i))
    [DecidableEq (Set (∀ i, α i))] :
    cylinder s (↑S : Set (∀ i : s, α i)) =
      ⋃₀ ((S.image fun z ↦ cylinder s ({z} : Set (∀ i : s, α i))) : Set (Set (∀ i, α i))) := by
  -- A point belongs to the cylinder exactly when its restriction is one of the finitely many words.
  ext ω
  constructor
  · intro hω
    rw [mem_cylinder] at hω
    refine Set.mem_sUnion.mpr ?_
    refine ⟨cylinder s ({s.restrict ω} : Set (∀ i : s, α i)), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨s.restrict ω, hω, rfl⟩
    · rw [mem_cylinder]
      simp
  · intro hω
    rcases Set.mem_sUnion.mp hω with ⟨u, hu, hωu⟩
    rcases Finset.mem_image.mp hu with ⟨z, hzS, rfl⟩
    rw [mem_cylinder] at hωu ⊢
    have hEq : s.restrict ω = z := by
      simpa using hωu
    simpa [hEq] using hzS

/-- Singleton cylinders with the same prefix length are
pairwise disjoint. -/
private theorem MeasureTheory.pairwiseDisjoint_cylinder_singleton_image {ι : Type*} {α : ι → Type*}
    (s : Finset ι) (S : Finset (∀ i : s, α i))
    [DecidableEq (Set (∀ i, α i))] :
    PairwiseDisjoint
      ((S.image fun z ↦ cylinder s ({z} : Set (∀ i : s, α i))) : Set (Set (∀ i, α i))) id := by
  -- Two different singleton cylinders cannot contain the same ambient point.
  rw [Set.PairwiseDisjoint]
  intro a ha b hb hab
  rcases Finset.mem_image.mp ha with ⟨za, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨zb, _, rfl⟩
  refine Set.disjoint_left.mpr ?_
  intro ω hωa hωb
  have hza : s.restrict ω = za := by
    simpa [mem_cylinder] using hωa
  have hzb : s.restrict ω = zb := by
    simpa [mem_cylinder] using hωb
  have hz : za = zb := hza.symm.trans hzb
  exact hab (by simp [hz])

/-- Over a finite nonempty alphabet, the union of the prefix-cylinder levels forms a semiring of sets. -/
theorem MeasureTheory.isSetSemiring_prefixCylinderFamily {E : Type u} [Finite E] [Nonempty E] :
    IsSetSemiring (MeasureTheory.prefixCylinderFamily E) := by
  classical
  refine
    { empty_mem := Or.inl rfl
      inter_mem := ?_
      sdiff_eq_sUnion' := ?_ }
  · intro s hs t ht
    rcases hs with rfl | ⟨n, x, rfl⟩
    · -- Intersecting with `∅` keeps the empty generator.
      left
      ext ω
      simp
    rcases ht with rfl | ⟨m, y, rfl⟩
    · -- The symmetric empty case is equally immediate.
      left
      ext ω
      simp
    by_cases hnm : n ≤ m
    · -- Compare the two cylinders on the longer prefix length `m + 1`.
      by_cases hcompat : ∀ i : Fin (n + 1),
          x i = y ⟨i, lt_of_lt_of_le i.2 (Nat.succ_le_succ hnm)⟩
      · right
        refine ⟨m, y, ?_⟩
        -- A compatible longer prefix determines the whole intersection.
        ext ω
        constructor
        · intro hω
          exact hω.2
        · intro hω
          refine ⟨?_, hω⟩
          intro i
          have hy :
              ω i = y ⟨i, lt_of_lt_of_le i.2 (Nat.succ_le_succ hnm)⟩ := by
            simpa using hω ⟨i, lt_of_lt_of_le i.2 (Nat.succ_le_succ hnm)⟩
          exact hy.trans (hcompat i).symm
      · left
        push Not at hcompat
        rcases hcompat with ⟨i, hi⟩
        -- An incompatible coordinate makes the intersection empty.
        ext ω
        constructor
        · intro hω
          have hx : ω i = x i := hω.1 i
          have hy : ω i = y ⟨i, lt_of_lt_of_le i.2 (Nat.succ_le_succ hnm)⟩ := by
            simpa using hω.2 ⟨i, lt_of_lt_of_le i.2 (Nat.succ_le_succ hnm)⟩
          exact (hi (hx.symm.trans hy)).elim
        · intro hω
          simp at hω
    · have hmn : m ≤ n := Nat.le_of_not_ge hnm
      by_cases hcompat : ∀ j : Fin (m + 1),
          y j = x ⟨j, lt_of_lt_of_le j.2 (Nat.succ_le_succ hmn)⟩
      · right
        refine ⟨n, x, ?_⟩
        -- In the symmetric compatible case, the longer `x`-cylinder survives.
        ext ω
        constructor
        · intro hω
          exact hω.1
        · intro hω
          refine ⟨hω, ?_⟩
          intro j
          have hx :
              ω j = x ⟨j, lt_of_lt_of_le j.2 (Nat.succ_le_succ hmn)⟩ := by
            simpa using hω ⟨j, lt_of_lt_of_le j.2 (Nat.succ_le_succ hmn)⟩
          exact hx.trans (hcompat j).symm
      · left
        push Not at hcompat
        rcases hcompat with ⟨j, hj⟩
        -- An incompatible coordinate again forces the intersection to be empty.
        ext ω
        constructor
        · intro hω
          have hy : ω j = y j := hω.2 j
          have hx : ω j = x ⟨j, lt_of_lt_of_le j.2 (Nat.succ_le_succ hmn)⟩ := by
            simpa using hω.1 ⟨j, lt_of_lt_of_le j.2 (Nat.succ_le_succ hmn)⟩
          exact (hj (hy.symm.trans hx)).elim
        · intro hω
          simp at hω
  · intro s hs t ht
    rcases hs with rfl | ⟨n, x, rfl⟩
    · -- The difference of `∅` from anything is still empty.
      refine ⟨∅, by simp, by simp, ?_⟩
      ext ω
      simp
    rcases ht with rfl | ⟨m, y, rfl⟩
    · -- Subtracting `∅` leaves the original cylinder as a one-piece decomposition.
      refine ⟨{{ω | ∀ i : Fin (n + 1), ω i = x i}}, ?_, ?_, ?_⟩
      · intro u hu
        have hu' : u = {ω | ∀ i : Fin (n + 1), ω i = x i} := by
          simpa using hu
        rw [hu']
        exact
          (Or.inr ⟨n, x, rfl⟩ :
            {ω | ∀ i : Fin (n + 1), ω i = x i} ∈ MeasureTheory.prefixCylinderFamily E)
      · simp
      · ext ω
        simp
    -- Lift both cylinders to the common prefix length and partition the finite base-set difference.
    let K := max (n + 1) (m + 1)
    let Word := ∀ i : Finset.range K, E
    let X : Set Word := {z | ∀ i : Fin (n + 1),
      z ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le i.2 (Nat.le_max_left _ _))⟩ = x i}
    let Y : Set Word := {z | ∀ i : Fin (m + 1),
      z ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le i.2 (Nat.le_max_right _ _))⟩ = y i}
    let S := (Set.toFinite (X \ Y)).toFinset
    let I : Finset (Set (ℕ → E)) :=
      S.image fun z ↦ cylinder (α := fun _ : ℕ ↦ E) (Finset.range K) ({z} : Set Word)
    have hKpos : 0 < K := by
      dsimp [K]
      exact lt_of_lt_of_le (Nat.succ_pos n) (Nat.le_max_left _ _)
    have hxEq :
        ({ω : ℕ → E | ∀ i : Fin (n + 1), ω i = x i} : Set (ℕ → E)) =
          cylinder (Finset.range K) (X) := by
      -- A word of length `K` belongs to the lifted base exactly when it extends `x`.
      ext ω
      rw [mem_cylinder]
      rfl
    have hyEq :
        ({ω : ℕ → E | ∀ i : Fin (m + 1), ω i = y i} : Set (ℕ → E)) =
          cylinder (Finset.range K) (Y) := by
      -- The second cylinder normalizes in the same way.
      ext ω
      rw [mem_cylinder]
      rfl
    refine ⟨I, ?_, ?_, ?_⟩
    · -- Each singleton cylinder in the decomposition is one of the textbook generators.
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
      exact MeasureTheory.cylinder_singleton_mem_prefixCylinderFamily hKpos z
    · exact MeasureTheory.pairwiseDisjoint_cylinder_singleton_image (α := fun _ : ℕ ↦ E) (Finset.range K) S
    · rw [hxEq, hyEq, sdiff_cylinder_same]
      simpa only [S, Set.Finite.coe_toFinset] using
        (MeasureTheory.cylinder_finset_eq_sUnion_singletons (α := fun _ : ℕ ↦ E) (Finset.range K) S)


/-- If `E` is finite and has more than one element, then
the cylinder family on `E^ℕ` is not a ring of sets. -/
theorem MeasureTheory.not_isSetRing_prefixCylinderFamily {E : Type u} [Finite E] [Nontrivial E] :
    ¬ IsSetRing (MeasureTheory.prefixCylinderFamily E) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  let firstCylinder : Set (ℕ → E) := {ω | ω 0 = a}
  let secondCylinder : Set (ℕ → E) := {ω | ω 0 = b}
  have hFirst : firstCylinder ∈ MeasureTheory.prefixCylinderFamily E := by
    -- A one-step cylinder is one of the basic generators.
    right
    refine ⟨0, (fun _ ↦ a), ?_⟩
    ext ω
    simp [firstCylinder]
  have hSecond : secondCylinder ∈ MeasureTheory.prefixCylinderFamily E := by
    -- Likewise for the cylinder fixing the first value to `b`.
    right
    refine ⟨0, (fun _ ↦ b), ?_⟩
    ext ω
    simp [secondCylinder]
  intro hRing
  have hUnion : firstCylinder ∪ secondCylinder ∈ MeasureTheory.prefixCylinderFamily E :=
    hRing.union_mem hFirst hSecond
  rcases hUnion with hEmpty | ⟨n, x, hx⟩
  · -- The union contains the constant `a`-sequence, so it cannot be empty.
    have hMem : (fun _ ↦ a) ∈ firstCylinder ∪ secondCylinder := by
      simp [firstCylinder]
    have : (fun _ ↦ a) ∈ (∅ : Set (ℕ → E)) := by
      rw [← hEmpty]
      exact hMem
    simp at this
  · -- Any positive-length cylinder fixes the first coordinate to a single value, but this union
    -- contains both the constant `a`- and the constant `b`-sequence.
    have hMemA : (fun _ ↦ a) ∈ {ω | ∀ i : Fin (n + 1), ω i = x i} := by
      have : (fun _ ↦ a) ∈ firstCylinder ∪ secondCylinder := by
        simp [firstCylinder]
      simpa [hx] using this
    have hMemB : (fun _ ↦ b) ∈ {ω | ∀ i : Fin (n + 1), ω i = x i} := by
      have : (fun _ ↦ b) ∈ firstCylinder ∪ secondCylinder := by
        simp [secondCylinder]
      simpa [hx] using this
    have ha0 : a = x 0 := by
      simpa using hMemA 0
    have hb0 : b = x 0 := by
      simpa using hMemB 0
    exact hab (ha0.trans hb0.symm)
