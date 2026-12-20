/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Lifting
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Sequential lifting of binary inequalities

For each variable in a lifting order, the next coefficient is the
right-hand side minus the supremum of the current linear form on the slice
where that variable is one and all remaining unlifted variables are zero.

For a binary feasible set and a valid base inequality, moving a variable
to the front weakly increases its coefficient, and moving it to the end
weakly decreases it, provided the original and reordered runs have
nonempty slices.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

open scoped BigOperators Matrix
open SequenceIndependentLifting

noncomputable section
@[expose] public section

section SequentialLiftingCoefficients

universe u

variable {ι : Type u} [DecidableEq ι]

/-- The slice used to compute the next sequential lifting coefficient of `x_j` after the
variables in `L` have already been lifted: the point lies in `S`, it satisfies `x_j = 1`, and
every still-unlifted variable outside `C ∪ L ∪ {j}` is fixed to `0`. -/
def sequential_lifting_slice
    (S : Set (ι → ℝ))
    (C L : Finset ι)
    (j : ι) : Set (ι → ℝ) :=
  {x | x ∈ S ∧ x j = 1 ∧ ∀ k, k ∉ insert j (C ∪ L) → x k = 0}

/-- Membership in `sequential_lifting_slice S C L j` means belonging to `S`, setting `x_j = 1`,
and forcing every as-yet-unlifted coordinate outside `C ∪ L ∪ {j}` to vanish. -/
theorem mem_sequential_lifting_slice_iff
    {S : Set (ι → ℝ)}
    {C L : Finset ι}
    {j : ι}
    {x : ι → ℝ} :
    x ∈ sequential_lifting_slice S C L j ↔
      x ∈ S ∧ x j = 1 ∧ ∀ k, k ∉ insert j (C ∪ L) → x k = 0 :=
  Iff.rfl

/-- The next coefficient assigned to `x_j` by the sequential lifting procedure after the
variables in `L` have already been lifted with current coefficient vector `c`. -/
def next_sequential_lifting_coefficient
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C L : Finset ι)
    (c : ι → ℝ)
    (β : ℝ)
    (j : ι) : ℝ :=
  β - sSup ((fun x ↦ c ⬝ᵥ x) '' sequential_lifting_slice S C L j)

/-- Expanding `next_sequential_lifting_coefficient S C L c β j` recovers the usual sequential
lifting formula `β - sup {c x | x ∈ S, x_j = 1, x_k = 0 for the still-unlifted variables}`. -/
theorem next_sequential_lifting_coefficient_eq
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C L : Finset ι)
    (c : ι → ℝ)
    (β : ℝ)
    (j : ι) :
    next_sequential_lifting_coefficient S C L c β j =
      β - sSup ((fun x ↦ c ⬝ᵥ x) '' sequential_lifting_slice S C L j) :=
  rfl

namespace SequentialLifting

/-- Runs sequential lifting along σ from lifted set L and coefficients c, returning both
components of the final state. Each step inserts its index and updates that coordinate. -/
def run
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ)
    (σ : List ι) : Finset ι × (ι → ℝ) :=
  match σ with
  | [] => (L, c)
  | j :: τ =>
      let αj := next_sequential_lifting_coefficient S C L c β j
      run S C β (insert j L) (Function.update c j αj) τ

end SequentialLifting

/-- The coefficient vector produced by sequentially lifting the indices in the arbitrary list
`σ`, starting from the already lifted set `L` and current coefficient vector `c`, with base
support `C` and right-hand side `β`. Each step updates its coordinate and inserts its index
into the lifted set. -/
def sequential_lifting_coefficients_from
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ)
    (σ : List ι) : ι → ℝ :=
  (SequentialLifting.run S C β L c σ).2

/-- Processing an empty list from any lifted set and coefficient vector leaves the vector
unchanged. -/
theorem sequential_lifting_coefficients_from_nil
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ) :
    sequential_lifting_coefficients_from S C β L c [] = c :=
  rfl

/-- Processing `j :: τ` first assigns the next lifting coefficient at `j`, inserts `j` into
the lifted set, and then processes `τ` from that updated state. -/
theorem sequential_lifting_coefficients_from_cons
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ)
    (j : ι)
    (τ : List ι) :
    sequential_lifting_coefficients_from S C β L c (j :: τ) =
      sequential_lifting_coefficients_from S C β (insert j L)
        (Function.update c j (next_sequential_lifting_coefficient S C L c β j)) τ :=
  rfl

/-- The coefficient vector obtained by sequentially lifting the indices in the arbitrary list
`σ`, starting from the base coefficients on `C` and the empty lifted set. For an admissible
complement order, this lifts exactly the variables outside `C` in that order. -/
def sequential_lifting_coefficients
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ)
    (σ : List ι) : ι → ℝ :=
  sequential_lifting_coefficients_from S C β ∅ (base_coefficients C α) σ

/-- With no variables left to lift, the sequential lifting coefficient vector is the original
base coefficient vector. -/
theorem sequential_lifting_coefficients_nil
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ) :
    sequential_lifting_coefficients S C α β [] = base_coefficients C α :=
  rfl

end SequentialLiftingCoefficients

section SequentialLiftingOrder

universe u

variable {ι : Type u} [DecidableEq ι]

/-- A sequential lifting order is a duplication-free list containing exactly the variables
outside the base support `C`. -/
def IsSequentialLiftingOrder
    [Fintype ι]
    (C : Finset ι)
    (σ : List ι) : Prop :=
  σ.Nodup ∧ σ.toFinset = Finset.univ \ C

/-- `IsSequentialLiftingOrder C σ` means that `σ` is duplication-free and its underlying finite
set is exactly the complement of `C`. -/
theorem isSequentialLiftingOrder_iff
    [Fintype ι]
    {C : Finset ι}
    {σ : List ι} :
    IsSequentialLiftingOrder C σ ↔
      σ.Nodup ∧ σ.toFinset = Finset.univ \ C :=
  Iff.rfl

/-- Starting with already lifted set `L`, a sequential lifting run along `σ` is feasible
when every stage has a nonempty slice in `S` with `x_j = 1` and the still-unlifted variables
outside `C ∪ L ∪ {j}` fixed to zero. After processing each `j`, the lifted set grows by `j`. -/
def sequentialLiftingFeasibleFrom
    (S : Set (ι → ℝ))
    (C L : Finset ι)
    (σ : List ι) : Prop :=
  match σ with
  | [] => True
  | j :: τ =>
      (sequential_lifting_slice S C L j).Nonempty ∧
        sequentialLiftingFeasibleFrom S C (insert j L) τ

/-- An empty lifting list is feasible from any already lifted set, since it uses no slices. -/
theorem sequentialLiftingFeasibleFrom_nil
    (S : Set (ι → ℝ))
    (C L : Finset ι) :
    sequentialLiftingFeasibleFrom S C L [] ↔ True :=
  Iff.rfl

/-- A lifting run starting with `j` is feasible exactly when the slice at `j` is nonempty and
the rest of the run is feasible after inserting `j` into the lifted set. -/
theorem sequentialLiftingFeasibleFrom_cons
    (S : Set (ι → ℝ))
    (C L : Finset ι)
    (j : ι)
    (τ : List ι) :
    sequentialLiftingFeasibleFrom S C L (j :: τ) ↔
      (sequential_lifting_slice S C L j).Nonempty ∧
        sequentialLiftingFeasibleFrom S C (insert j L) τ :=
  Iff.rfl

/-- Starting from the empty lifted set, a sequential lifting order is feasible for `S` if every
stagewise slice used to define the next coefficient is nonempty. This rules out taking
`sSup ∅` in the coefficient formula. -/
def IsFeasibleSequentialLiftingOrder
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (σ : List ι) : Prop :=
  sequentialLiftingFeasibleFrom S C ∅ σ

namespace IsSequentialLiftingOrder

/-- A sequential lifting order has no repeated indices. -/
theorem nodup
    [Fintype ι]
    {C : Finset ι}
    {σ : List ι}
    (hσ : IsSequentialLiftingOrder C σ) :
    σ.Nodup :=
  hσ.1

/-- The finite support of a sequential lifting order is exactly the complement of `C`. -/
theorem toFinset_eq
    [Fintype ι]
    {C : Finset ι}
    {σ : List ι}
    (hσ : IsSequentialLiftingOrder C σ) :
    σ.toFinset = Finset.univ \ C :=
  hσ.2

/-- In a sequential lifting order for `C`, an index appears exactly when it lies outside `C`. -/
theorem mem_iff
    [Fintype ι]
    {C : Finset ι}
    {σ : List ι}
    (hσ : IsSequentialLiftingOrder C σ)
    {j : ι} :
    j ∈ σ ↔ j ∉ C := by
  rw [← List.mem_toFinset, hσ.toFinset_eq]
  simp

/-- Moving a variable `j ∉ C` to the front of an admissible sequential lifting order preserves
admissibility. -/
theorem cons_erase
    [Fintype ι]
    {C : Finset ι}
    {σ : List ι}
    (hσ : IsSequentialLiftingOrder C σ)
    {j : ι}
    (hj : j ∉ C) :
    IsSequentialLiftingOrder C (j :: σ.erase j) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_cons]
    constructor
    · simp [hσ.nodup.mem_erase_iff]
    · simpa using hσ.nodup.erase j
  · ext k
    by_cases hk : k = j
    · simp [hk, hj]
    · simp [hk, hσ.nodup.mem_erase_iff, hσ.mem_iff]

/-- Moving a variable `j ∉ C` to the end of an admissible sequential lifting order preserves
admissibility. -/
theorem erase_append_single
    [Fintype ι]
    {C : Finset ι}
    {σ : List ι}
    (hσ : IsSequentialLiftingOrder C σ)
    {j : ι}
    (hj : j ∉ C) :
    IsSequentialLiftingOrder C (σ.erase j ++ [j]) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨by simpa using hσ.nodup.erase j, by simp, ?_⟩
    intro a ha b hb
    have hb' : b = j := by simpa using hb
    subst hb'
    simpa using (hσ.nodup.mem_erase_iff.1 ha).1
  · ext k
    by_cases hk : k = j
    · simp [hk, hj]
    · simp [hk, hσ.nodup.mem_erase_iff, hσ.mem_iff]

end IsSequentialLiftingOrder

end SequentialLiftingOrder

namespace SequentialLifting

universe u

variable {ι : Type u} [DecidableEq ι]

/-- A run over two concatenated lists continues the suffix from the state reached after
processing the prefix. -/
lemma run_append
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ)
    (σ₁ σ₂ : List ι) :
    run S C β L c (σ₁ ++ σ₂) =
      let state := run S C β L c σ₁
      run S C β state.1 state.2 σ₂ := by
  induction σ₁ generalizing L c with
  | nil =>
      -- The empty pre leaves the state unchanged.
      simp [run]
  | cons j τ ih =>
      -- After one step, recurse on the remaining pre.
      simp [run, ih]

/-- The final lifted set is the union of the initial lifted set and the indices in the run. -/
lemma run_liftedSet_eq
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ)
    (σ : List ι) :
    (run S C β L c σ).1 = L ∪ σ.toFinset := by
  induction σ generalizing L c with
  | nil =>
      -- No additional indices are lifted by the empty run.
      simp [run]
  | cons j τ ih =>
      -- A cons-step inserts `j` into the lifted set before recursing.
      simp [run, ih, Finset.insert_union, Finset.union_insert]

/-- A run preserves the coefficient at every index absent from the processed list. -/
lemma run_apply_of_not_mem
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ)
    (σ : List ι)
    {j : ι}
    (hj : j ∉ σ) :
    (run S C β L c σ).2 j = c j := by
  induction σ generalizing L c with
  | nil =>
      -- The empty suffix performs no updates at all.
      simp [run]
  | cons k τ ih =>
      -- The head update is at `k ≠ j`, so only the tail matters.
      have hjk : j ≠ k := by
        intro h
        apply hj
        simp [h]
      have hjτ : j ∉ τ := by
        intro hj'
        apply hj
        simp [hj']
      simpa [run, hjk] using
        ih (insert k L)
          (Function.update c k (next_sequential_lifting_coefficient S C L c β k))
          hjτ

omit [DecidableEq ι] in
/-- Two coefficient vectors yield the same dot product with x if they agree outside A
and x vanishes on A. -/
private lemma dotProduct_eq_of_zero_on_and_eq_off
    [Fintype ι]
    {A : Finset ι}
    {c₁ c₂ x : ι → ℝ}
    (hzero : ∀ k, k ∈ A → x k = 0)
    (heq : ∀ k, k ∉ A → c₁ k = c₂ k) :
    c₁ ⬝ᵥ x = c₂ ⬝ᵥ x := by
  -- Compare the summands coordinatewise, splitting on membership in `A`.
  rw [dotProduct, dotProduct]
  refine Finset.sum_congr rfl ?_
  intro k hk
  by_cases hkA : k ∈ A
  · simp [hzero k hkA]
  · simp [heq k hkA]

/-- If two functions agree on A ⊆ B, the image of A under the first lies in the image
of B under the second. -/
private lemma image_subset_of_subset_and_pointwise_eq
    {α β : Type*}
    {A B : Set α}
    {f g : α → β}
    (hsubset : A ⊆ B)
    (heq : ∀ x ∈ A, f x = g x) :
    f '' A ⊆ g '' B := by
  rw [Set.image_congr heq]
  exact Set.image_mono hsubset

/-- Enlarging the already lifted set relaxes the zero-coordinate restrictions on a stage slice. -/
lemma slice_mono
    (S : Set (ι → ℝ))
    (C : Finset ι)
    {L₁ L₂ : Finset ι}
    {j : ι}
    (hL : L₁ ⊆ L₂) :
    sequential_lifting_slice S C L₁ j ⊆ sequential_lifting_slice S C L₂ j := by
  intro x hx
  rcases (mem_sequential_lifting_slice_iff.mp hx) with ⟨hxS, hxj, hxzero⟩
  refine mem_sequential_lifting_slice_iff.mpr ⟨hxS, hxj, ?_⟩
  intro k hk
  apply hxzero
  intro hk'
  apply hk
  rcases Finset.mem_insert.mp hk' with rfl | hk'
  · simp
  · rcases Finset.mem_union.mp hk' with hkC | hkL1
    · exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_union.mpr <| Or.inl hkC
    · exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_union.mpr <| Or.inr (hL hkL1)

omit [DecidableEq ι] in
/-- The real binary cube {x | ∀ i, x i = 0 ∨ x i = 1} is finite on a finite index type. -/
private lemma finite_binaryCube
    [Finite ι] :
    Set.Finite ({x : ι → ℝ | ∀ i, x i = 0 ∨ x i = 1} : Set (ι → ℝ)) := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    (Set.Finite.pi' (t := fun _ : ι ↦ ({0, 1} : Set ℝ))
      (fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0))

/-- The objective values on a lifting slice of a binary set are bounded above because the
slice belongs to the finite binary cube. -/
private lemma objective_bddAbove
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C L : Finset ι)
    (c : ι → ℝ)
    (j : ι)
    (hS_binary : S ⊆ {x | ∀ i, x i = 0 ∨ x i = 1}) :
    BddAbove ((fun x ↦ c ⬝ᵥ x) '' sequential_lifting_slice S C L j) := by
  -- The slice is finite because `S` lies in the finite binary cube, so its image is finite too.
  have hslice_finite : (sequential_lifting_slice S C L j).Finite := by
    refine (finite_binaryCube (ι := ι)).subset ?_
    intro x hx
    exact hS_binary (mem_sequential_lifting_slice_iff.mp hx).1
  exact hslice_finite.image (fun x ↦ c ⬝ᵥ x) |>.bddAbove

/-- Feasibility along concatenated lists requires feasibility along the prefix and then
feasibility along the suffix with the prefix indices added to the lifted set. -/
lemma feasibleFrom_append_iff
    (S : Set (ι → ℝ))
    (C L : Finset ι)
    (σ₁ σ₂ : List ι) :
    sequentialLiftingFeasibleFrom S C L (σ₁ ++ σ₂) ↔
      sequentialLiftingFeasibleFrom S C L σ₁ ∧
        sequentialLiftingFeasibleFrom S C (L ∪ σ₁.toFinset) σ₂ := by
  induction σ₁ generalizing L with
  | nil =>
      -- With empty pre, this is just the identity decomposition.
      simp [sequentialLiftingFeasibleFrom]
  | cons j τ ih =>
      -- Peel off the head stage and recurse on the remaining pre.
      simp [sequentialLiftingFeasibleFrom, ih, and_assoc, Finset.insert_union, Finset.union_insert]

/-- The coefficient vector from an arbitrary initial state is the second projection of the run. -/
lemma coefficientsFrom_eq_run
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ)
    (σ : List ι) :
    sequential_lifting_coefficients_from S C β L c σ =
      (run S C β L c σ).2 :=
  rfl

/-- The sequential lifting coefficient vector is the coefficient component of the run starting
with the base coefficients on C and the empty lifted set. -/
lemma coefficients_eq_run
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ)
    (σ : List ι) :
    sequential_lifting_coefficients S C α β σ =
      (run S C β ∅ (base_coefficients C α) σ).2 :=
  coefficientsFrom_eq_run S C β ∅ (base_coefficients C α) σ

/-- Feasibility of a sequential lifting order is feasibility from the empty lifted set. -/
lemma feasible_iff_feasibleFrom_empty
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (σ : List ι) :
    IsFeasibleSequentialLiftingOrder S C σ ↔
      sequentialLiftingFeasibleFrom S C ∅ σ :=
  Iff.rfl

/-- In a run along pre ++ j :: tail, the final coefficient at j is the coefficient
assigned from the state after pre if j is absent from tail. -/
lemma run_apply_append_cons
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (β : ℝ)
    (L : Finset ι)
    (c : ι → ℝ)
    (pre tail : List ι)
    {j : ι}
    (hjtail : j ∉ tail) :
    (run S C β L c (pre ++ j :: tail)).2 j =
      next_sequential_lifting_coefficient S C
        (run S C β L c pre).1
        (run S C β L c pre).2
        β
        j := by
  -- First isolate the state reached after the pre.
  rw [run_append]
  -- Then the tail leaves the newly updated `j`-coordinate unchanged.
  let state := run S C β L c pre
  have hpreserve :
      (run S C β (insert j state.1)
          (Function.update state.2 j
            (next_sequential_lifting_coefficient S C state.1 state.2 β j)) tail).2 j =
        (Function.update state.2 j
          (next_sequential_lifting_coefficient S C state.1 state.2 β j)) j := by
    simpa [state] using
      run_apply_of_not_mem
        S C β (insert j state.1)
        (Function.update state.2 j
          (next_sequential_lifting_coefficient S C state.1 state.2 β j))
        tail
        hjtail
  -- Evaluating the updated function at `j` recovers the stage coefficient.
  simpa [run, state] using hpreserve

omit [DecidableEq ι] in
/-- In a duplication-free list pre ++ j :: tail, the two sublists are disjoint and
neither contains j. -/
private lemma splitNodupFacts
    {pre tail : List ι}
    {j : ι}
    (h : (pre ++ j :: tail).Nodup) :
    j ∉ pre ∧ j ∉ tail ∧ ∀ ⦃k : ι⦄, k ∈ pre → k ∉ tail := by
  -- Expand the nodup append relation once so the disjointness facts are available by projection.
  have hsplit :
      pre.Nodup ∧ (j ∉ tail ∧ tail.Nodup) ∧
        ∀ a ∈ pre, ¬a = j ∧ ∀ a₂ ∈ tail, ¬a = a₂ := by
    simpa [List.nodup_append] using h
  refine ⟨?_, hsplit.2.1.1, ?_⟩
  · intro hjpre
    exact (hsplit.2.2 j hjpre).1 rfl
  · intro k hkpre hktail
    exact (hsplit.2.2 k hkpre).2 k hktail rfl

/-- Erasing the middle index of a duplication-free list pre ++ j :: tail leaves
pre ++ tail. -/
private lemma erase_append_cons_of_nodup
    (pre tail : List ι)
    (j : ι)
    (h : (pre ++ j :: tail).Nodup) :
    (pre ++ j :: tail).erase j = pre ++ tail := by
  induction pre with
  | nil =>
      -- At the head, erasing `j` simply drops the front occurrence.
      simp
  | cons a pre ih =>
      -- Off the head, push the erase through and recurse on the smaller split.
      have hneq : a ≠ j := by
        have hfacts := splitNodupFacts (pre := a :: pre) (tail := tail) (j := j) h
        intro hEq
        exact hfacts.1 (by simp [hEq])
      have htail : (pre ++ j :: tail).Nodup := by
        simpa using h.of_cons
      simp [List.erase_cons_tail, hneq, ih htail]

omit [DecidableEq ι] in
/-- An index that belongs to a list gives a decomposition into a prefix, that index, and a tail. -/
private lemma splitAtMem
    {j : ι}
    : ∀ {σ : List ι}, j ∈ σ → ∃ pre tail, σ = pre ++ j :: tail
  | [], hjσ => by
      simp at hjσ
  | k :: σ, hjσ => by
      by_cases hkj : k = j
      · subst hkj
        exact ⟨[], σ, rfl⟩
      · have hjσ' : j ∈ σ := by
          rcases (List.mem_cons.1 hjσ) with hEq | hjσ'
          · exact False.elim <| hkj hEq.symm
          · exact hjσ'
        rcases splitAtMem hjσ' with ⟨pre, tail, hsplit⟩
        exact ⟨k :: pre, tail, by simp [hsplit]⟩

/-- Every first-stage objective value for j occurs at its stage in the admissible order.
The first-stage slice forces the coordinates changed by the prefix to vanish. -/
private lemma firstStageObjectiveImage_subset_splitStage
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ)
    {j : ι}
    (σ pre tail : List ι)
    (hσ : IsSequentialLiftingOrder C σ)
    (hsplit : σ = pre ++ j :: tail) :
    ((fun x ↦ base_coefficients C α ⬝ᵥ x) '' sequential_lifting_slice S C ∅ j) ⊆
      ((fun x ↦ (run S C β ∅ (base_coefficients C α) pre).2 ⬝ᵥ x) ''
        sequential_lifting_slice S C
          (run S C β ∅ (base_coefficients C α) pre).1
          j) := by
  let statePre := run S C β ∅ (base_coefficients C α) pre
  have hstatePreSet : statePre.1 = pre.toFinset := by
    simp [statePre, run_liftedSet_eq]
  have hnodup : (pre ++ j :: tail).Nodup := by
    simpa [hsplit] using hσ.nodup
  have hfacts := splitNodupFacts (pre := pre) (tail := tail) (j := j) hnodup
  have hjpre : j ∉ pre := hfacts.1
  have hsubset :
      sequential_lifting_slice S C ∅ j ⊆ sequential_lifting_slice S C statePre.1 j := by
    rw [hstatePreSet]
    exact slice_mono S C (by simp)
  refine image_subset_of_subset_and_pointwise_eq hsubset ?_
  intro x hx
  -- The split-stage coefficients agree with the base coefficients off `pre`, and the first-stage
  -- slice already forces every coordinate in `pre` to vanish.
  refine dotProduct_eq_of_zero_on_and_eq_off (A := pre.toFinset) ?_ ?_
  · intro k hkpre
    rcases mem_sequential_lifting_slice_iff.mp hx with ⟨_, _, hxzero⟩
    have hkpreList : k ∈ pre := by
      simpa using hkpre
    have hkσ : k ∈ σ := by
      have hkSplit : k ∈ pre ++ j :: tail := List.mem_append.2 <| Or.inl hkpreList
      simpa [hsplit] using hkSplit
    have hkC : k ∉ C := (hσ.mem_iff).1 hkσ
    have hkj : k ≠ j := by
      intro hEq
      subst hEq
      exact hjpre hkpreList
    exact hxzero k (by simp [hkC, hkj])
  · intro k hknotpre
    have hknotpreList : k ∉ pre := by
      simpa using hknotpre
    simpa [statePre] using
      (run_apply_of_not_mem
        S C β ∅ (base_coefficients C α) pre hknotpreList).symm

/-- Every objective value at the original stage for j occurs when j is lifted last.
The original slice forces the coordinates changed by the tail to vanish. -/
private lemma splitStageObjectiveImage_subset_lastStage
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ)
    {j : ι}
    (σ pre tail : List ι)
    (hσ : IsSequentialLiftingOrder C σ)
    (hsplit : σ = pre ++ j :: tail) :
    ((fun x ↦ (run S C β ∅ (base_coefficients C α) pre).2 ⬝ᵥ x) ''
        sequential_lifting_slice S C
          (run S C β ∅ (base_coefficients C α) pre).1
          j) ⊆
      ((fun x ↦ (run S C β ∅ (base_coefficients C α) (σ.erase j)).2 ⬝ᵥ x) ''
        sequential_lifting_slice S C
          (run S C β ∅ (base_coefficients C α) (σ.erase j)).1
          j) := by
  let statePre := run S C β ∅ (base_coefficients C α) pre
  let stateLast := run S C β ∅ (base_coefficients C α) (σ.erase j)
  have hnodup : (pre ++ j :: tail).Nodup := by
    simpa [hsplit] using hσ.nodup
  have hfacts := splitNodupFacts (pre := pre) (tail := tail) (j := j) hnodup
  have hjtail : j ∉ tail := hfacts.2.1
  have hpretail := hfacts.2.2
  have herase : σ.erase j = pre ++ tail := by
    simpa [hsplit] using erase_append_cons_of_nodup pre tail j hnodup
  have hstatePreSet : statePre.1 = pre.toFinset := by
    simp [statePre, run_liftedSet_eq]
  have hstateLastSet : stateLast.1 = (pre ++ tail).toFinset := by
    dsimp [stateLast]
    rw [herase]
    simp [run_liftedSet_eq]
  have hstateLastEq :
      stateLast = run S C β statePre.1 statePre.2 tail := by
    dsimp [stateLast, statePre]
    rw [herase, run_append]
  have hsubset :
      sequential_lifting_slice S C statePre.1 j ⊆ sequential_lifting_slice S C stateLast.1 j := by
    rw [hstatePreSet, hstateLastSet]
    refine slice_mono S C ?_
    intro k hkpre
    rw [List.mem_toFinset] at hkpre ⊢
    exact List.mem_append.2 <| Or.inl hkpre
  refine image_subset_of_subset_and_pointwise_eq hsubset ?_
  intro x hx
  rw [hstatePreSet] at hx
  -- Off the tail, the last-stage run preserves the split-stage coefficients, and on the tail the
  -- split-stage slice forces every coordinate to vanish.
  refine dotProduct_eq_of_zero_on_and_eq_off (A := tail.toFinset) ?_ ?_
  · intro k hktail
    rcases mem_sequential_lifting_slice_iff.mp hx with ⟨_, _, hxzero⟩
    have hktailList : k ∈ tail := by
      simpa using hktail
    have hkσ : k ∈ σ := by
      have hkSplit : k ∈ pre ++ j :: tail := by
        simp [hktailList]
      simpa [hsplit] using hkSplit
    have hkC : k ∉ C := (hσ.mem_iff).1 hkσ
    have hkj : k ≠ j := by
      intro hEq
      subst hEq
      exact hjtail hktailList
    have hknotpre : k ∉ pre := by
      intro hkpre
      exact hpretail hkpre hktailList
    exact hxzero k (by
      have hknotpreFinset : k ∉ pre.toFinset := by
        simpa using hknotpre
      simp [hkC, hknotpreFinset, hkj])
  · intro k hknottail
    have hknottailList : k ∉ tail := by
      simpa using hknottail
    have hpres :
        (run S C β statePre.1 statePre.2 tail).2 k = statePre.2 k := by
      simpa using
        run_apply_of_not_mem
          S C β statePre.1 statePre.2 tail hknottailList
    have hlast : stateLast.2 k = statePre.2 k := by
      exact (congrArg (fun s => s.2 k) hstateLastEq).trans hpres
    exact hlast.symm

/-- For a binary set, the coefficient assigned to j at its stage in an admissible
order is at most its first-stage coefficient when the move-to-front order is feasible. -/
private lemma splitStageCoefficientLeFirstStage
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ)
    (hS_binary : S ⊆ {x | ∀ i, x i = 0 ∨ x i = 1})
    {j : ι}
    (σ pre tail : List ι)
    (hσ : IsSequentialLiftingOrder C σ)
    (hsplit : σ = pre ++ j :: tail)
    (hfront_feasible : IsFeasibleSequentialLiftingOrder S C (j :: σ.erase j)) :
    next_sequential_lifting_coefficient S C
      (run S C β ∅ (base_coefficients C α) pre).1
      (run S C β ∅ (base_coefficients C α) pre).2
      β
      j ≤
    next_sequential_lifting_coefficient S C ∅ (base_coefficients C α) β j := by
  let statePre := run S C β ∅ (base_coefficients C α) pre
  let firstImage : Set ℝ :=
    (fun x ↦ base_coefficients C α ⬝ᵥ x) '' sequential_lifting_slice S C ∅ j
  let splitImage : Set ℝ :=
    (fun x ↦ statePre.2 ⬝ᵥ x) '' sequential_lifting_slice S C statePre.1 j
  have hsubset :
      firstImage ⊆ splitImage := by
    simpa [firstImage, splitImage, statePre] using
      firstStageObjectiveImage_subset_splitStage S C α β σ pre tail hσ hsplit
  have hsplit_bdd : BddAbove splitImage := by
    simpa [splitImage, statePre] using
      objective_bddAbove S C statePre.1 statePre.2 j hS_binary
  have hfirst_nonempty_slice : (sequential_lifting_slice S C ∅ j).Nonempty := by
    have hfrontLocal :=
      (feasible_iff_feasibleFrom_empty S C (j :: σ.erase j)).1 hfront_feasible
    have hfrontStages :
        (sequential_lifting_slice S C ∅ j).Nonempty ∧
          sequentialLiftingFeasibleFrom S C {j} (σ.erase j) := by
      simpa [sequentialLiftingFeasibleFrom] using hfrontLocal
    exact hfrontStages.1
  have hfirst_nonempty : firstImage.Nonempty := by
    rcases hfirst_nonempty_slice with ⟨x, hx⟩
    exact ⟨base_coefficients C α ⬝ᵥ x, ⟨x, hx, rfl⟩⟩
  have hsSup_le : sSup firstImage ≤ sSup splitImage := by
    refine csSup_le hfirst_nonempty ?_
    intro r hr
    exact le_csSup hsplit_bdd (hsubset hr)
  -- Re-expanding both coefficients turns the problem into the previously established supremum
  -- comparison.
  rw [next_sequential_lifting_coefficient_eq, next_sequential_lifting_coefficient_eq]
  change β - sSup splitImage ≤ β - sSup firstImage
  linarith

/-- For a binary set and a feasible admissible order, lifting j last assigns it a
coefficient at most the one assigned at its original stage. -/
private lemma lastStageCoefficientLeSplitStage
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ)
    (hS_binary : S ⊆ {x | ∀ i, x i = 0 ∨ x i = 1})
    {j : ι}
    (σ pre tail : List ι)
    (hσ : IsSequentialLiftingOrder C σ)
    (hsplit : σ = pre ++ j :: tail)
    (hσ_feasible : IsFeasibleSequentialLiftingOrder S C σ) :
    next_sequential_lifting_coefficient S C
      (run S C β ∅ (base_coefficients C α) (σ.erase j)).1
      (run S C β ∅ (base_coefficients C α) (σ.erase j)).2
      β
      j ≤
    next_sequential_lifting_coefficient S C
      (run S C β ∅ (base_coefficients C α) pre).1
      (run S C β ∅ (base_coefficients C α) pre).2
      β
      j := by
  let statePre := run S C β ∅ (base_coefficients C α) pre
  let stateLast := run S C β ∅ (base_coefficients C α) (σ.erase j)
  let splitImage : Set ℝ :=
    (fun x ↦ statePre.2 ⬝ᵥ x) '' sequential_lifting_slice S C statePre.1 j
  let lastImage : Set ℝ :=
    (fun x ↦ stateLast.2 ⬝ᵥ x) '' sequential_lifting_slice S C stateLast.1 j
  have hsubset :
      splitImage ⊆ lastImage := by
    simpa [splitImage, lastImage, statePre, stateLast] using
      splitStageObjectiveImage_subset_lastStage S C α β σ pre tail hσ hsplit
  have hlast_bdd : BddAbove lastImage := by
    simpa [lastImage, stateLast] using
      objective_bddAbove S C stateLast.1 stateLast.2 j hS_binary
  have hstatePreSet : statePre.1 = pre.toFinset := by
    simp [statePre, run_liftedSet_eq]
  have hσLocal := (feasible_iff_feasibleFrom_empty S C σ).1 hσ_feasible
  have hsplitLocal : sequentialLiftingFeasibleFrom S C ∅ (pre ++ j :: tail) := by
    simpa [hsplit] using hσLocal
  have happ :
      sequentialLiftingFeasibleFrom S C ∅ pre ∧
        sequentialLiftingFeasibleFrom S C pre.toFinset (j :: tail) := by
    simpa using
      (feasibleFrom_append_iff S C ∅ pre (j :: tail)).1 hsplitLocal
  have hsplit_nonempty_slice : (sequential_lifting_slice S C statePre.1 j).Nonempty := by
    rw [hstatePreSet]
    have hsplitStages :
        (sequential_lifting_slice S C pre.toFinset j).Nonempty ∧
          sequentialLiftingFeasibleFrom S C (insert j pre.toFinset) tail := by
      simpa [sequentialLiftingFeasibleFrom] using happ.2
    exact hsplitStages.1
  have hsplit_nonempty : splitImage.Nonempty := by
    rcases hsplit_nonempty_slice with ⟨x, hx⟩
    exact ⟨statePre.2 ⬝ᵥ x, ⟨x, hx, rfl⟩⟩
  have hsSup_le : sSup splitImage ≤ sSup lastImage := by
    refine csSup_le hsplit_nonempty ?_
    intro r hr
    exact le_csSup hlast_bdd (hsubset hr)
  -- Re-expanding both coefficients turns the comparison into the supremum inequality above.
  rw [next_sequential_lifting_coefficient_eq, next_sequential_lifting_coefficient_eq]
  change β - sSup lastImage ≤ β - sSup splitImage
  linarith

/-- For a binary set and a valid base inequality on the face supported on C, moving
j ∉ C to the front of a feasible admissible lifting order weakly increases its coefficient
when the reordered list is feasible. -/
theorem coefficient_le_move_front
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ)
    (hS_binary : S ⊆ {x | ∀ i, x i = 0 ∨ x i = 1})
    (hbase :
      is_valid_inequality
        {x | x ∈ S ∧ ∀ k, k ∉ C → x k = 0}
        (base_coefficients C α)
        β)
    {j : ι}
    (hj : j ∉ C)
    (σ : List ι)
    (hσ : IsSequentialLiftingOrder C σ)
    (hσ_feasible : IsFeasibleSequentialLiftingOrder S C σ)
    (hfront_feasible : IsFeasibleSequentialLiftingOrder S C (j :: σ.erase j)) :
    (sequential_lifting_coefficients S C α β σ) j ≤
      (sequential_lifting_coefficients S C α β (j :: σ.erase j)) j := by
  let _ := hbase
  let _ := hσ_feasible
  have hjσ : j ∈ σ := (hσ.mem_iff).2 hj
  rcases splitAtMem hjσ with ⟨pre, tail, hsplit⟩
  have hnodup : (pre ++ j :: tail).Nodup := by
    simpa [hsplit] using hσ.nodup
  have hjtail : j ∉ tail := (splitNodupFacts (pre := pre) (tail := tail) (j := j) hnodup).2.1
  have hfrontOrder : IsSequentialLiftingOrder C (j :: σ.erase j) :=
    IsSequentialLiftingOrder.cons_erase hσ hj
  have hjerase : j ∉ σ.erase j := by
    have hfrontNodup : j ∉ σ.erase j ∧ (σ.erase j).Nodup := by
      simpa using hfrontOrder.nodup
    exact hfrontNodup.1
  have hσcoord :
      (sequential_lifting_coefficients S C α β σ) j =
        next_sequential_lifting_coefficient S C
          (run S C β ∅ (base_coefficients C α) pre).1
          (run S C β ∅ (base_coefficients C α) pre).2
          β
          j := by
    rw [coefficients_eq_run]
    simpa [hsplit] using
      run_apply_append_cons
        S C β ∅ (base_coefficients C α) pre tail hjtail
  have hfrontCoord :
      (sequential_lifting_coefficients S C α β (j :: σ.erase j)) j =
        next_sequential_lifting_coefficient S C ∅ (base_coefficients C α) β j := by
    rw [coefficients_eq_run]
    simpa [run] using
      run_apply_append_cons
        S C β ∅ (base_coefficients C α) [] (σ.erase j) hjerase
  -- Compare the stage coefficient inside `σ` with the coefficient obtained by moving `j` to the
  -- front, then rewrite both public coordinates to those stage values.
  calc
    (sequential_lifting_coefficients S C α β σ) j
        =
          next_sequential_lifting_coefficient S C
            (run S C β ∅ (base_coefficients C α) pre).1
            (run S C β ∅ (base_coefficients C α) pre).2
            β
            j := hσcoord
    _ ≤ next_sequential_lifting_coefficient S C ∅ (base_coefficients C α) β j :=
      splitStageCoefficientLeFirstStage S C α β hS_binary σ pre tail hσ hsplit hfront_feasible
    _ = (sequential_lifting_coefficients S C α β (j :: σ.erase j)) j := hfrontCoord.symm

/-- For a binary set and a valid base inequality on the face supported on C, moving
j ∉ C to the end of a feasible admissible lifting order weakly decreases its coefficient
when the reordered list is feasible. -/
theorem move_last_coefficient_le
    [Fintype ι]
    (S : Set (ι → ℝ))
    (C : Finset ι)
    (α : ι → ℝ)
    (β : ℝ)
    (hS_binary : S ⊆ {x | ∀ i, x i = 0 ∨ x i = 1})
    (hbase :
      is_valid_inequality
        {x | x ∈ S ∧ ∀ k, k ∉ C → x k = 0}
        (base_coefficients C α)
        β)
    {j : ι}
    (hj : j ∉ C)
    (σ : List ι)
    (hσ : IsSequentialLiftingOrder C σ)
    (hσ_feasible : IsFeasibleSequentialLiftingOrder S C σ)
    (hlast_feasible : IsFeasibleSequentialLiftingOrder S C (σ.erase j ++ [j])) :
    (sequential_lifting_coefficients S C α β (σ.erase j ++ [j])) j ≤
      (sequential_lifting_coefficients S C α β σ) j := by
  let _ := hbase
  let _ := hlast_feasible
  have hjσ : j ∈ σ := (hσ.mem_iff).2 hj
  rcases splitAtMem hjσ with ⟨pre, tail, hsplit⟩
  have hnodup : (pre ++ j :: tail).Nodup := by
    simpa [hsplit] using hσ.nodup
  have hjtail : j ∉ tail := (splitNodupFacts (pre := pre) (tail := tail) (j := j) hnodup).2.1
  have hlastCoord :
      (sequential_lifting_coefficients S C α β (σ.erase j ++ [j])) j =
        next_sequential_lifting_coefficient S C
          (run S C β ∅ (base_coefficients C α) (σ.erase j)).1
          (run S C β ∅ (base_coefficients C α) (σ.erase j)).2
          β
          j := by
    rw [coefficients_eq_run]
    simpa using
      run_apply_append_cons
        S C β ∅ (base_coefficients C α) (σ.erase j) [] (by simp)
  have hσcoord :
      (sequential_lifting_coefficients S C α β σ) j =
        next_sequential_lifting_coefficient S C
          (run S C β ∅ (base_coefficients C α) pre).1
          (run S C β ∅ (base_coefficients C α) pre).2
          β
          j := by
    rw [coefficients_eq_run]
    simpa [hsplit] using
      run_apply_append_cons
        S C β ∅ (base_coefficients C α) pre tail hjtail
  -- Compare the last-stage coefficient with the split-stage coefficient inside `σ`, then rewrite
  -- both public coordinates to those stage values.
  calc
    (sequential_lifting_coefficients S C α β (σ.erase j ++ [j])) j
        =
          next_sequential_lifting_coefficient S C
            (run S C β ∅ (base_coefficients C α) (σ.erase j)).1
            (run S C β ∅ (base_coefficients C α) (σ.erase j)).2
            β
            j := hlastCoord
    _ ≤ next_sequential_lifting_coefficient S C
          (run S C β ∅ (base_coefficients C α) pre).1
          (run S C β ∅ (base_coefficients C α) pre).2
          β
          j := lastStageCoefficientLeSplitStage S C α β hS_binary σ pre tail hσ hsplit hσ_feasible
    _ = (sequential_lifting_coefficients S C α β σ) j := hσcoord.symm

end SequentialLifting
