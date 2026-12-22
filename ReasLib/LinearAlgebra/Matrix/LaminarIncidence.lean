/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Finset.Laminar
public import ReasLib.LinearAlgebra.Matrix.Incidence
public import ReasLib.LinearAlgebra.Matrix.TotalUnimodularBicoloring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Total unimodularity of laminar incidence matrices

In a laminar family, any two sets that intersect are nested. The integer
incidence matrix with these sets as row supports is totally unimodular.
For any selection of rows, the proof colors each row by the parity of the
number of selected strict supersets of its support. The rows containing a
given element form an inclusion chain, so their colors alternate and the
difference of the two color sums is zero or one in each column.
-/

open scoped BigOperators

public section

namespace Matrix

universe u

variable {V : Type} [DecidableEq V]

/-- Any finite row-selected image of a laminar family is still laminar. -/
private lemma selected_row_image_isLaminar
    {ι : Type u} [Fintype ι]
    (𝒮 : Finset (Finset V))
    (h𝒮 : Finset.IsLaminar 𝒮)
    (row : ι ↪ 𝒮) :
    Finset.IsLaminar (Finset.univ.image fun i ↦ ((row i : 𝒮) : Finset V)) := by
  -- Any two chosen rows come from members of the original laminar family, so the same nesting
  -- condition applies after passing to the image family.
  intro S T hS hT hInt
  rcases Finset.mem_image.1 hS with ⟨i, -, rfl⟩
  rcases Finset.mem_image.1 hT with ⟨k, -, rfl⟩
  exact h𝒮 (row i).2 (row k).2 hInt

/-- If the support family is laminar, the supports of any two selected rows
containing a fixed element are comparable by inclusion. -/
private lemma selected_rows_containing_element_are_nested
    {ι : Type u}
    (𝒮 : Finset (Finset V))
    (h𝒮 : Finset.IsLaminar 𝒮)
    (row : ι ↪ 𝒮)
    {j : V} {i k : ι}
    (hij : j ∈ (((row i : 𝒮) : Finset V)))
    (hkj : j ∈ (((row k : 𝒮) : Finset V))) :
    (((row i : 𝒮) : Finset V) ⊆ ((row k : 𝒮) : Finset V)) ∨
      (((row k : 𝒮) : Finset V) ⊆ ((row i : 𝒮) : Finset V)) := by
  -- The common element `j` witnesses a nonempty intersection, so laminarity forces comparability.
  have hInt :
      ((((row i : 𝒮) : Finset V) ∩ (((row k : 𝒮) : Finset V))).Nonempty) := by
    exact ⟨j, Finset.mem_inter.2 ⟨hij, hkj⟩⟩
  exact h𝒮 (row i).2 (row k).2 hInt

/-- The support attached to a selected row index is the underlying member
of the laminar family. -/
private def selected_row_support
    {ι : Type u}
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮) (i : ι) : Finset V :=
  ((row i : 𝒮) : Finset V)

/-- The finite set of selected row indices whose supports contain `j`. -/
private def selected_rows_containing
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮) (j : V) : Finset ι :=
  Finset.univ.filter fun i ↦ j ∈ selected_row_support 𝒮 row i

/-- The strict supersets of a selected row inside a chosen finite row
set. -/
private def strict_selected_supersets
    {ι : Type u} [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮) (I : Finset ι) (i : ι) : Finset ι :=
  I.filter fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k

/-- The depth of a selected row is the number of strict selected
supersets above it. -/
private def strict_selected_supersets_card
    {ι : Type u} [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮) (I : Finset ι) (i : ι) : ℕ :=
  (strict_selected_supersets 𝒮 row I i).card

/-- The even-depth selected rows. -/
private def depth_parity_red
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮) : Finset ι :=
  Finset.univ.filter fun i ↦ Even (strict_selected_supersets_card 𝒮 row Finset.univ i)

/-- The odd-depth selected rows. -/
private def depth_parity_blue
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮) : Finset ι :=
  Finset.univ.filter fun i ↦ ¬ Even (strict_selected_supersets_card 𝒮 row Finset.univ i)

omit [DecidableEq V] in
/-- Distinct selected row indices have distinct underlying supports. -/
private lemma selected_row_support_injective
    {ι : Type u}
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮) :
    Function.Injective (selected_row_support 𝒮 row) := by
  -- The row embedding is already injective into the subtype of family members, so equality of
  -- supports forces equality of row indices.
  intro i k hik
  apply row.injective
  apply Subtype.ext
  exact hik

omit [DecidableEq V] in
/-- Among a nonempty finite set of indices with assigned supports, some index has
maximum support cardinality. -/
private lemma exists_card_maximal_member
    {ι : Type u}
    (I : Finset ι)
    (hI : I.Nonempty)
    (support : ι → Finset V) :
    ∃ m ∈ I, ∀ i ∈ I, (support i).card ≤ (support m).card := by
  classical
  let cardValues : Finset ℕ := I.image fun i ↦ (support i).card
  have hCardValues : cardValues.Nonempty := by
    rcases hI with ⟨i, hi⟩
    exact ⟨(support i).card, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
  let c := cardValues.max' hCardValues
  have hcMem : c ∈ cardValues := Finset.max'_mem _ _
  rcases Finset.mem_image.1 hcMem with ⟨m, hmI, hmc⟩
  refine ⟨m, hmI, ?_⟩
  intro i hi
  have hmem : (support i).card ∈ cardValues := Finset.mem_image.2 ⟨i, hi, rfl⟩
  calc
    (support i).card ≤ c := by
      exact Finset.le_max' _ _ hmem
    _ = (support m).card := hmc.symm

omit [DecidableEq V] in
/-- For an inclusion chain of distinct supports, every support remaining after erasing
a maximum-cardinality index is a strict subset of the erased support. -/
private lemma support_strictSubset_maximal_of_mem_erase
    {ι : Type u} [DecidableEq ι]
    (I : Finset ι)
    (support : ι → Finset V)
    {m i : ι}
    (hmI : m ∈ I)
    (hiI : i ∈ I.erase m)
    (hmaxCard : ∀ k ∈ I, (support k).card ≤ (support m).card)
    (hchain : ∀ a ∈ I, ∀ b ∈ I, support a ⊆ support b ∨ support b ⊆ support a)
    (hinj : Function.Injective support) :
    support i ⊂ support m := by
  have hiMem : i ∈ I := (Finset.mem_erase.1 hiI).2
  have him : i ≠ m := (Finset.mem_erase.1 hiI).1
  rcases hchain i hiMem m hmI with hiSub | hmSub
  · -- The chain comparability gives the forward inclusion, so it remains to rule out equality.
    refine ⟨hiSub, ?_⟩
    intro hmSub'
    have hsEq : support m = support i :=
      Finset.eq_of_subset_of_card_le hmSub' (hmaxCard i hiMem)
    exact him (hinj hsEq).symm
  · -- The opposite inclusion contradicts maximality unless the supports are equal, which
    -- injectivity forbids because `i` survived erasing `m`.
    have hsEq : support m = support i :=
      Finset.eq_of_subset_of_card_le hmSub (hmaxCard i hiMem)
    exact (him ((hinj hsEq).symm)).elim

/-- A selected row whose support is contained only in its own support among the selected rows
has no strict selected supersets. -/
private lemma strict_selected_supersets_eq_empty_of_maximal
    {ι : Type u} [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮)
    (I : Finset ι)
    {m : ι}
    (hmI : m ∈ I)
    (hmax : ∀ i ∈ I, selected_row_support 𝒮 row m ⊆ selected_row_support 𝒮 row i → i = m) :
    strict_selected_supersets 𝒮 row I m = ∅ := by
  -- Every candidate strict superset would contradict maximality.
  ext k
  constructor
  · intro hk
    rcases Finset.mem_filter.1 hk with ⟨hkI, hkStrict⟩
    have hkm : k = m := hmax k hkI hkStrict.1
    subst hkm
    simpa using hkStrict.2 (by intro x hx; exact hx)
  · intro hk
    simp at hk

/-- Erasing a chosen strict superset removes exactly that one index from
the strict-superset filter. -/
private lemma strict_selected_supersets_eq_insert_of_erase_max
    {ι : Type u} [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮)
    (I : Finset ι)
    {m i : ι}
    (hmI : m ∈ I)
    (hiI : i ∈ I.erase m)
    (him : selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row m) :
    strict_selected_supersets 𝒮 row I i =
      insert m (strict_selected_supersets 𝒮 row (I.erase m) i) := by
  -- Rewriting the filter membership on both sides shows that the only removed strict superset is
  -- the chosen index `m`.
  ext k
  by_cases hk : k = m
  · subst hk
    simp [strict_selected_supersets, hmI, him]
  · simp [strict_selected_supersets, hk, Finset.mem_erase]

/-- A selected row whose support is contained only in its own support among the selected rows
has strict-superset depth zero. -/
private lemma strict_selected_supersets_card_eq_zero_of_maximal
    {ι : Type u} [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮)
    (I : Finset ι)
    {m : ι}
    (hmI : m ∈ I)
    (hmax : ∀ i ∈ I, selected_row_support 𝒮 row m ⊆ selected_row_support 𝒮 row i → i = m) :
    strict_selected_supersets_card 𝒮 row I m = 0 := by
  -- Read the depth directly from the exact empty-filter description.
  rw [strict_selected_supersets_card, strict_selected_supersets_eq_empty_of_maximal 𝒮 row I hmI hmax]
  simp

/-- Erasing a selected strict superset of a remaining row's support decreases that row's
strict-superset depth by exactly one. -/
private lemma strict_selected_supersets_card_erase_max
    {ι : Type u} [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮)
    (I : Finset ι)
    {m i : ι}
    (hmI : m ∈ I)
    (hiI : i ∈ I.erase m)
    (him : selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row m)
    (hmax : ∀ k ∈ I.erase m,
        selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k →
          k ∈ strict_selected_supersets 𝒮 row (I.erase m) i) :
    strict_selected_supersets_card 𝒮 row I i =
      strict_selected_supersets_card 𝒮 row (I.erase m) i + 1 := by
  -- Read the depth shift from the exact insert decomposition of the strict-superset filter.
  rw [strict_selected_supersets_card, strict_selected_supersets_card]
  rw [strict_selected_supersets_eq_insert_of_erase_max 𝒮 row I hmI hiI him]
  have hmNotMem : m ∉ strict_selected_supersets 𝒮 row (I.erase m) i := by
    simp [strict_selected_supersets]
  rw [Finset.card_insert_of_notMem hmNotMem]

/-- An index whose support is contained only in its own support among the indexed supports
has an empty strict-superset filter. -/
private lemma strict_supersets_eq_empty_of_maximal
    {ι : Type u} [DecidableEq ι]
    (I : Finset ι)
    (support : ι → Finset V)
    {m : ι}
    (hmI : m ∈ I)
    (hmax : ∀ i ∈ I, support m ⊆ support i → i = m) :
    I.filter (fun k ↦ support m ⊂ support k) = ∅ := by
  -- Any candidate strict superset would contradict the maximality witness `hmax`.
  ext k
  constructor
  · intro hk
    rcases Finset.mem_filter.1 hk with ⟨hkI, hkStrict⟩
    have hkm : k = m := hmax k hkI hkStrict.1
    subst hkm
    exact (hkStrict.2 subset_rfl).elim
  · intro hk
    simp at hk

/-- If the support at `m` strictly contains the support at a remaining index `i`, the
original strict-superset filter at `i` is obtained by inserting `m` into the filter after erasure. -/
private lemma strict_supersets_eq_insert_of_erase_maximal
    {ι : Type u} [DecidableEq ι]
    (I : Finset ι)
    (support : ι → Finset V)
    {m i : ι}
    (hmI : m ∈ I)
    (hiI : i ∈ I.erase m)
    (him : support i ⊂ support m) :
    I.filter (fun k ↦ support i ⊂ support k) =
      insert m ((I.erase m).filter (fun k ↦ support i ⊂ support k)) := by
  -- The only strict superset lost when passing to `I.erase m` is the maximal member `m` itself.
  ext k
  by_cases hk : k = m
  · subst hk
    simp [hmI, him]
  · simp [hk, Finset.mem_erase]

/-- Adding one strict superset flips the parity sign in the alternating
chain sum. -/
private lemma alternating_chain_term_succ (n : ℕ) :
    (if Even (n + 1) then (1 : ℤ) else -1) =
      -(if Even n then (1 : ℤ) else -1) := by
  -- A successor toggles parity, so the alternating `±1` weight changes sign.
  by_cases hEven : Even n
  · simp [Nat.even_add_one, hEven]
  · simp [Nat.even_add_one, hEven]

/-- Along a finite chain of distinct sets through a common point, the
depth-parity alternating sum is always `0` or `1`. -/
private lemma common_point_chain_alternating_sum_zero_or_one
    {ι : Type u} [DecidableEq ι]
    (I : Finset ι)
    (support : ι → Finset V)
    {j : V}
    (hj : ∀ i ∈ I, j ∈ support i)
    (hchain : ∀ i ∈ I, ∀ k ∈ I, support i ⊆ support k ∨ support k ⊆ support i)
    (hinj : Function.Injective support) :
    Finset.sum I
        (fun i ↦ if Even ((I.filter fun k ↦ support i ⊂ support k).card) then (1 : ℤ) else -1) = 0 ∨
      Finset.sum I
        (fun i ↦ if Even ((I.filter fun k ↦ support i ⊂ support k).card) then (1 : ℤ) else -1) = 1 := by
  classical
  -- Erase a maximal support, show its term contributes `1`, and show every
  -- remaining term flips sign because the erased maximal support adds exactly one strict superset.
  refine Finset.strongInductionOn I ?_ j hj hchain hinj
  intro I ih j hj hchain hinj
  let weight : Finset ι → ι → ℤ := fun K i ↦
    if Even ((K.filter fun k ↦ support i ⊂ support k).card) then (1 : ℤ) else -1
  by_cases hI : I.Nonempty
  · rcases exists_card_maximal_member I hI support with ⟨m, hmI, hmaxCard⟩
    have hmMax : ∀ k ∈ I, support m ⊆ support k → k = m := by
      -- Equal cardinality upgrades the maximal inclusion to equality, and injectivity identifies
      -- the index of that support.
      intro k hk hkSub
      have hEq : support m = support k :=
        Finset.eq_of_subset_of_card_le hkSub (hmaxCard k hk)
      exact (hinj hEq).symm
    have hmWeight : weight I m = 1 := by
      -- The maximal support has no strict supersets, so its depth is zero and hence even.
      have hEmpty :
          I.filter (fun k ↦ support m ⊂ support k) = ∅ :=
        strict_supersets_eq_empty_of_maximal I support hmI hmMax
      simp [weight, hEmpty]
    have hTailWeight :
        ∀ i ∈ I.erase m, weight I i = -(weight (I.erase m) i) := by
      -- Erasing the maximal support removes exactly one strict superset above each remaining set.
      intro i hiI
      have him :
          support i ⊂ support m :=
        support_strictSubset_maximal_of_mem_erase I support hmI hiI hmaxCard hchain hinj
      have hFilter :
          I.filter (fun k ↦ support i ⊂ support k) =
            insert m ((I.erase m).filter (fun k ↦ support i ⊂ support k)) :=
        strict_supersets_eq_insert_of_erase_maximal I support hmI hiI him
      have hmNotMem : m ∉ (I.erase m).filter (fun k ↦ support i ⊂ support k) := by
        simp
      have hCard :
          (I.filter fun k ↦ support i ⊂ support k).card =
            ((I.erase m).filter fun k ↦ support i ⊂ support k).card + 1 := by
        rw [hFilter, Finset.card_insert_of_notMem hmNotMem]
      simpa [weight, hCard] using
        alternating_chain_term_succ (((I.erase m).filter fun k ↦ support i ⊂ support k).card)
    have hTailSum :
        Finset.sum (I.erase m) (weight I) =
          -Finset.sum (I.erase m) (weight (I.erase m)) := by
      -- Summing the pointwise sign flip over the erased family converts the tail into the
      -- negative of the smaller alternating sum.
      calc
        Finset.sum (I.erase m) (weight I) =
            Finset.sum (I.erase m) (fun i ↦ -(weight (I.erase m) i)) := by
              refine Finset.sum_congr rfl ?_
              intro i hiI
              exact hTailWeight i hiI
        _ = -Finset.sum (I.erase m) (weight (I.erase m)) := by
              rw [Finset.sum_neg_distrib]
    have hjErase : ∀ i ∈ I.erase m, j ∈ support i := by
      -- The common point condition restricts to the erased family.
      intro i hiI
      exact hj i (Finset.mem_erase.1 hiI).2
    have hchainErase :
        ∀ i ∈ I.erase m, ∀ k ∈ I.erase m, support i ⊆ support k ∨ support k ⊆ support i := by
      -- The chain comparability also restricts to the erased family.
      intro i hiI k hkI
      exact hchain i (Finset.mem_erase.1 hiI).2 k (Finset.mem_erase.1 hkI).2
    rcases ih (I.erase m) (Finset.erase_ssubset hmI) j hjErase hchainErase hinj with hErase | hErase
    · -- If the smaller alternating sum is `0`, adding the maximal `+1` term yields `1`.
      right
      have hGoal : Finset.sum I (weight I) = 1 := by
        rw [(Finset.sum_erase_add (s := I) (a := m) (f := weight I) hmI).symm]
        rw [hTailSum, hmWeight, hErase]
        norm_num
      simpa [weight] using hGoal
    · -- If the smaller alternating sum is `1`, the maximal `+1` term cancels the tail `-1`.
      left
      have hGoal : Finset.sum I (weight I) = 0 := by
        rw [(Finset.sum_erase_add (s := I) (a := m) (f := weight I) hmI).symm]
        rw [hTailSum, hmWeight, hErase]
        norm_num
      simpa [weight] using hGoal
  · -- The empty chain contributes the empty sum, which is `0`.
    left
    have hEmpty : I = ∅ := Finset.not_nonempty_iff_eq_empty.1 hI
    simp [hEmpty]

/-- For any support family, the red-minus-blue column sum for the depth-parity
coloring is a sum over selected rows whose supports contain `j`. Each such row
contributes `1` if the number of strict supersets of its support among those rows
is even and `-1` if it is odd. -/
private lemma selected_row_bicoloring_difference_eq_chain_alternating_sum
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (row : ι ↪ 𝒮)
    (j : V) :
    row_bicoloring_difference ((Matrix.ofRowSupports 𝒮).submatrix row id)
        (depth_parity_red 𝒮 row) (depth_parity_blue 𝒮 row) j =
      Finset.sum (selected_rows_containing 𝒮 row j)
        (fun i ↦
          if Even
              (((selected_rows_containing 𝒮 row j).filter
                  fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k).card)
            then (1 : ℤ)
            else -1) := by
  classical
  -- Expand the red and blue contributions as universal sums with pointwise signs.
  rw [row_bicoloring_difference_apply]
  have hRed :
      (depth_parity_red 𝒮 row).sum
          (fun i ↦ ((Matrix.ofRowSupports 𝒮).submatrix row id) i j) =
        Finset.univ.sum
          (fun i ↦
            if Even (strict_selected_supersets_card 𝒮 row Finset.univ i) then
              ((Matrix.ofRowSupports 𝒮).submatrix row id) i j
            else 0) := by
    simpa [depth_parity_red] using
      (Finset.sum_filter
        (s := Finset.univ)
        (p := fun i ↦ Even (strict_selected_supersets_card 𝒮 row Finset.univ i))
        (f := fun i ↦ ((Matrix.ofRowSupports 𝒮).submatrix row id) i j))
  have hBlue :
      (depth_parity_blue 𝒮 row).sum
          (fun i ↦ ((Matrix.ofRowSupports 𝒮).submatrix row id) i j) =
        Finset.univ.sum
          (fun i ↦
            if ¬ Even (strict_selected_supersets_card 𝒮 row Finset.univ i) then
              ((Matrix.ofRowSupports 𝒮).submatrix row id) i j
            else 0) := by
    simpa [depth_parity_blue] using
      (Finset.sum_filter
        (s := Finset.univ)
        (p := fun i ↦ ¬ Even (strict_selected_supersets_card 𝒮 row Finset.univ i))
        (f := fun i ↦ ((Matrix.ofRowSupports 𝒮).submatrix row id) i j))
  rw [hRed, hBlue, ← Finset.sum_sub_distrib]
  -- Reexpress the target as a universal sum so that each row can be simplified independently.
  rw [selected_rows_containing, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases hij : j ∈ selected_row_support 𝒮 row i
  · -- Once `i` contains `j`, every strict selected superset of `i` also contains `j`, so the
    -- global and local depth counts agree.
    have hSupersets :
        strict_selected_supersets 𝒮 row Finset.univ i =
          (selected_rows_containing 𝒮 row j).filter
            (fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k) := by
      ext k
      constructor
      · intro hk
        rcases Finset.mem_filter.1 hk with ⟨hkUniv, hkStrict⟩
        refine Finset.mem_filter.2 ?_
        constructor
        · exact Finset.mem_filter.2 ⟨hkUniv, hkStrict.1 hij⟩
        · exact hkStrict
      · intro hk
        rcases Finset.mem_filter.1 hk with ⟨hkSelected, hkStrict⟩
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hkSelected).1, hkStrict⟩
    have hijRow : j ∈ (((row i : 𝒮) : Finset V)) := by
      simpa [selected_row_support] using hij
    have hEntry :
        ((Matrix.ofRowSupports 𝒮).submatrix row id) i j = 1 := by
      simp [Matrix.submatrix_apply, Matrix.ofRowSupports_apply, hijRow]
    by_cases hEven : Even (strict_selected_supersets_card 𝒮 row Finset.univ i)
    · -- Even depth means a `+1` contribution from the selected row.
      have hGlobalNotOdd :
          ¬ Odd (strict_selected_supersets_card 𝒮 row Finset.univ i) :=
        Nat.not_odd_iff_even.2 hEven
      have hLocalEven :
          Even
            (((selected_rows_containing 𝒮 row j).filter
                fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k).card) := by
        simpa [strict_selected_supersets_card, hSupersets] using hEven
      have hLocalNotOdd :
          ¬ Odd
            (((selected_rows_containing 𝒮 row j).filter
                fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k).card) :=
        Nat.not_odd_iff_even.2 hLocalEven
      have hTargetEven :
          Even
            ((Finset.univ.filter fun k ↦ j ∈ selected_row_support 𝒮 row k).filter
              fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k).card := by
        simpa [selected_rows_containing] using hLocalEven
      rw [hEntry]
      simp [hEven, hTargetEven, hij]
    · -- Odd depth means the blue contribution survives with sign `-1`.
      have hGlobalOdd :
          Odd (strict_selected_supersets_card 𝒮 row Finset.univ i) :=
        Nat.not_even_iff_odd.1 hEven
      have hLocalOdd :
          Odd
            (((selected_rows_containing 𝒮 row j).filter
                fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k).card) := by
        simpa [strict_selected_supersets_card, hSupersets] using (Nat.not_even_iff_odd.1 hEven)
      have hLocalNotEven :
          ¬ Even
            (((selected_rows_containing 𝒮 row j).filter
                fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k).card) :=
        Nat.not_even_iff_odd.2 hLocalOdd
      have hTargetOdd :
          Odd
            ((Finset.univ.filter fun k ↦ j ∈ selected_row_support 𝒮 row k).filter
              fun k ↦ selected_row_support 𝒮 row i ⊂ selected_row_support 𝒮 row k).card := by
        simpa [selected_rows_containing] using hLocalOdd
      rw [hEntry]
      simp [hEven, hTargetOdd, hij]
  · -- Rows not containing `j` contribute zero on both sides.
    have hijRow : j ∉ (((row i : 𝒮) : Finset V)) := by
      simpa [selected_row_support] using hij
    have hEntry :
        ((Matrix.ofRowSupports 𝒮).submatrix row id) i j = 0 := by
      simp [Matrix.submatrix_apply, Matrix.ofRowSupports_apply, hijRow]
    rw [hEntry]
    by_cases hEven : Even (strict_selected_supersets_card 𝒮 row Finset.univ i)
    · have hGlobalNotOdd :
          ¬ Odd (strict_selected_supersets_card 𝒮 row Finset.univ i) :=
        Nat.not_odd_iff_even.2 hEven
      simp [hEven, hij]
    · have hGlobalOdd :
          Odd (strict_selected_supersets_card 𝒮 row Finset.univ i) :=
        Nat.not_even_iff_odd.1 hEven
      simp [hEven, hij]

/-- Parity of strict selected-row depth yields an equitable row
bicoloring for every selected row submatrix of a laminar family. -/
private lemma selected_laminar_rows_depth_parity_is_equitable_row_bicoloring
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (𝒮 : Finset (Finset V))
    (h𝒮 : Finset.IsLaminar 𝒮)
    (row : ι ↪ 𝒮) :
    is_equitable_row_bicoloring
      ((Matrix.ofRowSupports 𝒮).submatrix row id)
      (depth_parity_red 𝒮 row)
      (depth_parity_blue 𝒮 row) := by
  classical
  rw [is_equitable_row_bicoloring_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- The red and blue classes are the even/odd partition of the row depths.
    refine Finset.disjoint_left.2 ?_
    intro i hiRed hiBlue
    exact (Finset.mem_filter.1 hiBlue).2 ((Finset.mem_filter.1 hiRed).2)
  · -- Every selected row has either even or odd depth.
    ext i
    by_cases hEven : Even (strict_selected_supersets_card 𝒮 row Finset.univ i)
    · simp [depth_parity_red, depth_parity_blue, hEven]
    · simp [depth_parity_red, depth_parity_blue, hEven, Nat.not_even_iff_odd.1 hEven]
  · intro j
    -- Bridge the column difference to the chain alternating sum for the rows containing `j`.
    rw [selected_row_bicoloring_difference_eq_chain_alternating_sum 𝒮 row j]
    have hj :
        ∀ i ∈ selected_rows_containing 𝒮 row j, j ∈ selected_row_support 𝒮 row i := by
      intro i hi
      exact (Finset.mem_filter.1 hi).2
    have hchain :
        ∀ i ∈ selected_rows_containing 𝒮 row j,
          ∀ k ∈ selected_rows_containing 𝒮 row j,
            selected_row_support 𝒮 row i ⊆ selected_row_support 𝒮 row k ∨
              selected_row_support 𝒮 row k ⊆ selected_row_support 𝒮 row i := by
      intro i hi k hk
      exact selected_rows_containing_element_are_nested 𝒮 h𝒮 row
        (hij := (Finset.mem_filter.1 hi).2)
        (hkj := (Finset.mem_filter.1 hk).2)
    -- The chain lemma now applies directly to the rows containing `j`.
    rcases common_point_chain_alternating_sum_zero_or_one
        (I := selected_rows_containing 𝒮 row j)
        (support := selected_row_support 𝒮 row)
        hj hchain (selected_row_support_injective 𝒮 row) with hsum | hsum
    · exact Or.inl hsum
    · exact Or.inr (Or.inl hsum)

/-- The integer incidence matrix of a finite laminar family of subsets is totally unimodular. -/
theorem isTotallyUnimodular_ofRowSupports_of_isLaminar
    (𝒮 : Finset (Finset V)) (h𝒮 : Finset.IsLaminar 𝒮) :
    (Matrix.ofRowSupports 𝒮).IsTotallyUnimodular := by
  -- Color each selected row by the parity of its strict-superset depth.
  refine
    (Matrix.isTotallyUnimodular_iff_equitableRowBicoloring.{0, 0, 0}
      (Matrix.ofRowSupports 𝒮)).2 ?_
  intro ι _ _ row
  refine ⟨depth_parity_red 𝒮 row, depth_parity_blue 𝒮 row, ?_⟩
  exact selected_laminar_rows_depth_parity_is_equitable_row_bicoloring 𝒮 h𝒮 row

end Matrix
