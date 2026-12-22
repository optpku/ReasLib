/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Laminar families of finsets

A finite family is laminar if every pair of intersecting members is nested.
Relabeling the ground elements by an equivalence preserves laminarity.
For a nonempty finite ground set, a laminar family of subsets has at most
twice as many members as the ground set has elements. The proof splits the
nonempty members into branches under their disjoint maximal members.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 4.12.
-/

public section

variable {V : Type*} [DecidableEq V]

/-- A finite family of subsets of `V` is laminar when any two members with nonempty intersection
are nested. -/
@[expose] def Finset.IsLaminar (𝒮 : Finset (Finset V)) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ∈ 𝒮 → T ∈ 𝒮 → (S ∩ T).Nonempty → S ⊆ T ∨ T ⊆ S

/-- Relabeling every member of a laminar family along an equivalence
preserves laminarity. -/
theorem Finset.IsLaminar.image_finsetCongr {γ β : Type*}
    [DecidableEq γ] [DecidableEq β] (e : γ ≃ β)
    {𝒮 : Finset (Finset γ)} (h𝒮 : Finset.IsLaminar 𝒮) :
    Finset.IsLaminar (𝒮.image (e.finsetCongr)) := by
  intro S T hS hT hST
  rcases Finset.mem_image.1 hS with ⟨S', hS', hSdef⟩
  rcases Finset.mem_image.1 hT with ⟨T', hT', hTdef⟩
  subst hSdef hTdef
  have hST' : (S' ∩ T').Nonempty := by
    rcases hST with ⟨b, hb⟩
    refine ⟨e.symm b, ?_⟩
    simpa only [Finset.mem_inter, Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hb
  rcases h𝒮 hS' hT' hST' with hsub | hsub
  · left
    intro b hb
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv] at hb ⊢
    exact hsub hb
  · right
    intro b hb
    simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv] at hb ⊢
    exact hsub hb

open scoped BigOperators

namespace Finset

/-- The maximal nonempty members of a finite family. -/
private def maximal_nonempty_members (𝒮 : Finset (Finset V)) : Finset (Finset V) :=
  (𝒮.erase ∅).filter (fun R ↦ ∀ U ∈ 𝒮.erase ∅, R ⊂ U → False)

/-- Every nonempty member lies inside a maximal nonempty member. -/
private lemma exists_maximal_nonempty_member_containing
    (𝒮 : Finset (Finset V))
    {S : Finset V}
    (hS : S ∈ 𝒮.erase ∅) :
    ∃ R ∈ maximal_nonempty_members 𝒮, S ⊆ R := by
  classical
  let supersets : Finset (Finset V) := (𝒮.erase ∅).filter (fun U ↦ S ⊆ U)
  have hSupersets : supersets.Nonempty := by
    -- The seed set `S` itself belongs to the family of supersets.
    refine ⟨S, Finset.mem_filter.2 ⟨hS, subset_rfl⟩⟩
  let cardValues : Finset ℕ := supersets.image fun U ↦ U.card
  have hCardValues : cardValues.Nonempty := by
    rcases hSupersets with ⟨U, hU⟩
    exact ⟨U.card, Finset.mem_image.2 ⟨U, hU, rfl⟩⟩
  let c := cardValues.max' hCardValues
  have hcMem : c ∈ cardValues := Finset.max'_mem _ _
  rcases Finset.mem_image.1 hcMem with ⟨R, hR, hRc⟩
  have hmaxR : ∀ U ∈ supersets, U.card ≤ R.card := by
    intro U hU
    have hUCard : U.card ∈ cardValues := Finset.mem_image.2 ⟨U, hU, rfl⟩
    calc
      U.card ≤ c := Finset.le_max' _ _ hUCard
      _ = R.card := hRc.symm
  refine ⟨R, ?_, (Finset.mem_filter.1 hR).2⟩
  refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hR).1, ?_⟩
  intro U hU hRU
  -- Any strict larger superset of `R` would still lie in the supersets family, contradicting the
  -- maximal-cardinality choice of `R`.
  have hUSupersets : U ∈ supersets := by
    refine Finset.mem_filter.2 ⟨hU, ?_⟩
    exact Set.Subset.trans ((Finset.mem_filter.1 hR).2) hRU.1
  have hCardLe : U.card ≤ R.card := hmaxR U hUSupersets
  have hCardLt : R.card < U.card := Finset.card_lt_card hRU
  exact (Nat.not_lt_of_ge hCardLe hCardLt).elim

/-- Distinct maximal nonempty members of a laminar family are disjoint. -/
private lemma maximal_nonempty_members_pairwise_disjoint
    (𝒮 : Finset (Finset V))
    (h𝒮 : Finset.IsLaminar 𝒮) :
    Set.PairwiseDisjoint
      (((maximal_nonempty_members 𝒮 : Finset (Finset V)) : Set (Finset V)))
      (fun R ↦ R) := by
  intro R hR T hT hRT
  refine Finset.disjoint_left.2 ?_
  intro x hxR hxT
  have hRerase : R ∈ 𝒮.erase ∅ := (Finset.mem_filter.1 hR).1
  have hTerase : T ∈ 𝒮.erase ∅ := (Finset.mem_filter.1 hT).1
  have hRmem : R ∈ 𝒮 := (Finset.mem_erase.1 hRerase).2
  have hTmem : T ∈ 𝒮 := (Finset.mem_erase.1 hTerase).2
  have hInt : (R ∩ T).Nonempty := ⟨x, Finset.mem_inter.2 ⟨hxR, hxT⟩⟩
  rcases h𝒮 hRmem hTmem hInt with hRTSub | hTRSub
  · -- Overlap forces comparability, and maximality rules out a strict containment.
    have hStrict : R ⊂ T := ⟨hRTSub, by
      intro hTR
      exact hRT (Finset.Subset.antisymm hRTSub hTR)⟩
    exact ((Finset.mem_filter.1 hR).2 T hTerase hStrict).elim
  · -- The symmetric strict-containment case is ruled out the same way.
    have hStrict : T ⊂ R := ⟨hTRSub, by
      intro hRT'
      exact hRT (Finset.Subset.antisymm hRT' hTRSub)⟩
    exact ((Finset.mem_filter.1 hT).2 R hRerase hStrict).elim

/-- After deleting `∅` from a laminar family, the remaining members split into pairwise
disjoint branches under the maximal nonempty members, which are themselves pairwise disjoint. -/
private lemma maximal_nonempty_members_biUnion_eq_erase_empty
    (𝒮 : Finset (Finset V))
    (h𝒮 : Finset.IsLaminar 𝒮) :
    let roots := maximal_nonempty_members 𝒮
    let branch := fun R ↦ (𝒮.erase ∅).filter (fun S ↦ S ⊆ R)
    (𝒮.erase ∅ = roots.biUnion branch) ∧
      Set.PairwiseDisjoint (((roots : Finset (Finset V)) : Set (Finset V))) branch ∧
      Set.PairwiseDisjoint (((roots : Finset (Finset V)) : Set (Finset V))) (fun R ↦ R) := by
  classical
  dsimp
  have hRoots :
      Set.PairwiseDisjoint
        (((maximal_nonempty_members 𝒮 : Finset (Finset V)) : Set (Finset V)))
        (fun R ↦ R) :=
    maximal_nonempty_members_pairwise_disjoint 𝒮 h𝒮
  refine ⟨?_, ?_, hRoots⟩
  · -- Every nonempty family member belongs to the branch below some maximal nonempty root.
    ext S
    constructor
    · intro hS
      rcases exists_maximal_nonempty_member_containing 𝒮 hS with ⟨R, hR, hSR⟩
      exact Finset.mem_biUnion.2 ⟨R, hR, Finset.mem_filter.2 ⟨hS, hSR⟩⟩
    · intro hS
      rcases Finset.mem_biUnion.1 hS with ⟨R, -, hSR⟩
      exact (Finset.mem_filter.1 hSR).1
  · -- Two distinct roots have disjoint underlying sets, so no nonempty family member can lie in
    -- both corresponding branches.
    intro R hR T hT hRT
    refine Finset.disjoint_left.2 ?_
    intro S hSR hST
    have hSNonempty : S.Nonempty := by
      exact Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 (Finset.mem_filter.1 hSR).1).1
    rcases hSNonempty with ⟨x, hxS⟩
    have hxR : x ∈ R := (Finset.mem_filter.1 hSR).2 hxS
    have hxT : x ∈ T := (Finset.mem_filter.1 hST).2 hxS
    exact (Finset.disjoint_left.1 (hRoots hR hT hRT)) hxR hxT

/-- The disjoint maximal nonempty roots occupy at most the whole ground
set. -/
private lemma sum_card_maximal_nonempty_members_le_card
    (N : Finset V)
    (𝒮 : Finset (Finset V))
    (h𝒮N : ∀ ⦃S : Finset V⦄, S ∈ 𝒮 → S ⊆ N)
    (h𝒮 : Finset.IsLaminar 𝒮) :
    ∑ R ∈ maximal_nonempty_members 𝒮, R.card ≤ N.card := by
  classical
  have hRoots :
      Set.PairwiseDisjoint
        (((maximal_nonempty_members 𝒮 : Finset (Finset V)) : Set (Finset V)))
        (fun R ↦ R) :=
    maximal_nonempty_members_pairwise_disjoint 𝒮 h𝒮
  have hUnionSub :
      (maximal_nonempty_members 𝒮).biUnion id ⊆ N := by
    intro x hx
    rcases Finset.mem_biUnion.1 hx with ⟨R, hR, hxR⟩
    exact h𝒮N (Finset.mem_erase.1 (Finset.mem_filter.1 hR).1).2 hxR
  -- Rewrite the sum of root cardinalities as the cardinality of their disjoint union.
  calc
    ∑ R ∈ maximal_nonempty_members 𝒮, R.card =
        ((maximal_nonempty_members 𝒮).biUnion id).card := by
          simpa using (Finset.card_biUnion (s := maximal_nonempty_members 𝒮) (t := id) hRoots).symm
    _ ≤ N.card := Finset.card_le_card hUnionSub

/-- After erasing `R` from a laminar family with no empty member, its cardinality is the sum
of the sizes of the branches under the remaining maximal members. -/
private lemma cardEraseRoot_eq_sum_childBranchCards
    (T : Finset (Finset V)) {R : Finset V}
    (hEmpty : ∅ ∉ T)
    (hT : Finset.IsLaminar T) :
    let children := maximal_nonempty_members (T.erase R)
    let branch := fun C ↦ (T.erase R).filter (fun S ↦ S ⊆ C)
    (T.erase R).card = ∑ C ∈ children, (branch C).card := by
  classical
  dsimp
  have hEmptyErase : ∅ ∉ T.erase R := by
    simp [hEmpty]
  have hEraseLaminar : Finset.IsLaminar (T.erase R) := by
    -- Laminarity restricts directly to the family with the root removed.
    intro S U hS hU hInt
    exact hT (Finset.mem_erase.1 hS).2 (Finset.mem_erase.1 hU).2 hInt
  rcases maximal_nonempty_members_biUnion_eq_erase_empty (𝒮 := T.erase R) hEraseLaminar with
    ⟨hDecomp, hPairwise, _⟩
  have hDecomp' :
      T.erase R =
        (maximal_nonempty_members (T.erase R)).biUnion
          (fun C ↦ (T.erase R).filter (fun S ↦ S ⊆ C)) := by
    -- The erased family already has no empty member, so the existing decomposition applies
    -- without changing the carrier.
    simpa [hEmptyErase] using hDecomp
  have hPairwise' :
      Set.PairwiseDisjoint
        ((((maximal_nonempty_members (T.erase R)) : Finset (Finset V)) : Set (Finset V)))
        (fun C ↦ (T.erase R).filter (fun S ↦ S ⊆ C)) := by
    -- The disjointness statement simplifies in the same way.
    simpa [hEmptyErase] using hPairwise
  calc
    (T.erase R).card =
        ((maximal_nonempty_members (T.erase R)).biUnion
          (fun C ↦ (T.erase R).filter (fun S ↦ S ⊆ C))).card := by
            exact congrArg Finset.card hDecomp'
    _ = ∑ C ∈ maximal_nonempty_members (T.erase R),
          ((T.erase R).filter (fun S ↦ S ⊆ C)).card := by
          simpa using
            (Finset.card_biUnion
              (s := maximal_nonempty_members (T.erase R))
              (t := fun C ↦ (T.erase R).filter (fun S ↦ S ⊆ C))
              hPairwise')

/-- If all members of `T` are subsets of `R`, every maximal nonempty member of
`T.erase R` is a strict subset of `R`. -/
private lemma maximalNonemptyMember_eraseRoot_strictSubset
    (T : Finset (Finset V)) {R C : Finset V}
    (hTR : ∀ ⦃S : Finset V⦄, S ∈ T → S ⊆ R)
    (hC : C ∈ maximal_nonempty_members (T.erase R)) :
    C ⊂ R := by
  have hCErase : C ∈ ((T.erase R).erase ∅) := (Finset.mem_filter.1 hC).1
  have hCTerase : C ∈ T.erase R := (Finset.mem_erase.1 hCErase).2
  have hCT : C ∈ T := (Finset.mem_erase.1 hCTerase).2
  have hCR : C ⊆ R := hTR hCT
  refine ⟨hCR, ?_⟩
  intro hRC
  -- If `R ⊆ C` as well, then `C = R`, contradicting that `R` was erased from the family.
  have hEq : C = R := Finset.Subset.antisymm hCR hRC
  exact (Finset.mem_erase.1 hCTerase).1 hEq

omit [DecidableEq V] in
/-- For a finite family `children` of nonempty sets, adding the number of summands
to `∑ C ∈ children, (2 * C.card - 1)` gives `2 * ∑ C ∈ children, C.card`. -/
private lemma sum_two_mul_card_sub_one_add_card
    (children : Finset (Finset V))
    (hChildren : ∀ C ∈ children, C.Nonempty) :
    (∑ C ∈ children, (2 * C.card - 1)) + children.card =
      2 * ∑ C ∈ children, C.card := by
  -- Combine the constant `+1` contributions into a single sum and then factor out the leading `2`.
  calc
    (∑ C ∈ children, (2 * C.card - 1)) + children.card =
        (∑ C ∈ children, (2 * C.card - 1)) + ∑ C ∈ children, 1 := by
          simp
    _ = ∑ C ∈ children, ((2 * C.card - 1) + 1) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ C ∈ children, 2 * C.card := by
          refine Finset.sum_congr rfl ?_
          intro C hC
          have hCcardPos : 1 ≤ C.card := (hChildren C hC).card_pos
          omega
    _ = 2 * ∑ C ∈ children, C.card := by
          symm
          exact Finset.mul_sum children (fun C ↦ C.card) 2

/-- A laminar family containing a nonempty root `R`, all of whose members are nonempty
subsets of `R`, has at most `2 * R.card - 1` members. -/
private lemma rootedLaminarSubsetFamily_card_le_two_mul_card_sub_one
    (R : Finset V) (T : Finset (Finset V))
    (hR : R.Nonempty)
    (hroot : R ∈ T)
    (hTR : ∀ ⦃S : Finset V⦄, S ∈ T → S ⊆ R)
    (hEmpty : ∅ ∉ T)
    (hT : Finset.IsLaminar T) :
    T.card ≤ 2 * R.card - 1 := by
  classical
  revert hR hroot hTR hEmpty hT T
  refine Finset.strongInductionOn R ?_
  intro R ih T hR hroot hTR hEmpty hT
  let children : Finset (Finset V) := maximal_nonempty_members (T.erase R)
  let branch : Finset V → Finset (Finset V) := fun C ↦ (T.erase R).filter (fun S ↦ S ⊆ C)
  have hEraseCard :
      (T.erase R).card = ∑ C ∈ children, (branch C).card := by
    -- Normalize the erased family into a sum of the branch cardinalities.
    simpa [children, branch] using
      cardEraseRoot_eq_sum_childBranchCards (T := T) (R := R) hEmpty hT
  have hEraseLaminar : Finset.IsLaminar (T.erase R) := by
    -- Laminarity is inherited by every subfamily defined by erasing one member.
    intro S U hS hU hInt
    exact hT (Finset.mem_erase.1 hS).2 (Finset.mem_erase.1 hU).2 hInt
  have hEraseSub : ∀ ⦃S : Finset V⦄, S ∈ T.erase R → S ⊆ R := by
    -- Every remaining member still lies inside the distinguished root.
    intro S hS
    exact hTR (Finset.mem_erase.1 hS).2
  have hSumChildrenCards :
      ∑ C ∈ children, C.card ≤ R.card := by
    -- The children are disjoint subsets of `R`, so their total size is bounded by `|R|`.
    simpa [children] using
      sum_card_maximal_nonempty_members_le_card
        (N := R) (𝒮 := T.erase R)
        (h𝒮N := by
          intro S hS
          exact hEraseSub hS)
        (h𝒮 := hEraseLaminar)
  have hChildNonempty :
      ∀ C ∈ children, C.Nonempty := by
    intro C hC
    have hCmem : C ∈ maximal_nonempty_members (T.erase R) := by
      simpa [children] using hC
    exact Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 (Finset.mem_filter.1 hCmem).1).1
  have hChildBranchBound :
      ∀ C ∈ children, (branch C).card ≤ 2 * C.card - 1 := by
    intro C hC
    have hCmem : C ∈ maximal_nonempty_members (T.erase R) := by
      simpa [children] using hC
    have hCStrict : C ⊂ R :=
      maximalNonemptyMember_eraseRoot_strictSubset
        (T := T) (R := R) hTR hCmem
    have hCNonempty : C.Nonempty := by
      -- Maximal nonempty members are, by definition, nonempty.
      exact hChildNonempty C hC
    have hCRoot : C ∈ branch C := by
      -- The root of a branch belongs to its own branch.
      have hCTerase : C ∈ T.erase R := by
        exact (Finset.mem_erase.1 (Finset.mem_filter.1 hCmem).1).2
      exact Finset.mem_filter.2 ⟨hCTerase, subset_rfl⟩
    have hBranchSub : ∀ ⦃S : Finset V⦄, S ∈ branch C → S ⊆ C := by
      -- Every member of the branch is filtered by containment in `C`.
      intro S hS
      exact (Finset.mem_filter.1 hS).2
    have hBranchEmpty : ∅ ∉ branch C := by
      -- The original family has no empty member, so neither does any branch.
      intro hEmptyBranch
      exact hEmpty ((Finset.mem_erase.1 (Finset.mem_filter.1 hEmptyBranch).1).2)
    have hBranchLam : Finset.IsLaminar (branch C) := by
      -- Laminarity also restricts to each branch.
      intro S U hS hU hInt
      exact hT
        ((Finset.mem_erase.1 (Finset.mem_filter.1 hS).1).2)
        ((Finset.mem_erase.1 (Finset.mem_filter.1 hU).1).2)
        hInt
    -- The induction hypothesis applies because every branch root is a strict subset of `R`.
    exact ih C hCStrict (branch C) hCNonempty hCRoot hBranchSub hBranchEmpty hBranchLam
  have hBranchBoundSum :
      ∑ C ∈ children, (branch C).card ≤ ∑ C ∈ children, (2 * C.card - 1) := by
    -- Sum the branchwise rooted bounds over all children.
    refine Finset.sum_le_sum ?_
    intro C hC
    exact hChildBranchBound C hC
  by_cases hChildrenEmpty : children = ∅
  · have hEraseCardZero : (T.erase R).card = 0 := by
      -- If there are no children, then the erased family is empty.
      simpa [hChildrenEmpty] using hEraseCard
    have hTCard : T.card = 1 := by
      -- The family then consists only of the root `R`.
      have hCard := Finset.card_erase_add_one hroot
      omega
    have hRCardPos : 1 ≤ R.card := hR.card_pos
    omega
  · have hChildrenNonempty : children.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 =>
      hChildrenEmpty (Finset.card_eq_zero.1 h0))
    by_cases hChildrenOne : children.card = 1
    · rcases Finset.card_eq_one.1 hChildrenOne with ⟨C, hChildrenEq⟩
      have hC : C ∈ children := by
        simp [hChildrenEq]
      have hEraseCardSingle : (T.erase R).card = (branch C).card := by
        -- With one child, the erased family is exactly that one branch.
        simpa [hChildrenEq] using hEraseCard
      have hCStrict : C ⊂ R :=
        maximalNonemptyMember_eraseRoot_strictSubset
          (T := T) (R := R) hTR (by simpa [children] using hC)
      have hCcardLt : C.card < R.card := Finset.card_lt_card hCStrict
      have hBranchBound : (branch C).card ≤ 2 * C.card - 1 := hChildBranchBound C hC
      have hTCard : T.card = (branch C).card + 1 := by
        -- Add the root `R` back to the single branch.
        have hCard := Finset.card_erase_add_one hroot
        omega
      omega
    · have hChildrenTwo : 2 ≤ children.card := by
        have hChildrenCardPos : 1 ≤ children.card := hChildrenNonempty.card_pos
        omega
      have hWeightedBound :
          ∑ C ∈ children, (2 * C.card - 1) ≤ 2 * R.card - 2 := by
        -- At least two children pay for the `- children.card` term in the weighted sum.
        have hTwice :
            2 * (∑ C ∈ children, C.card) ≤ 2 * R.card :=
          Nat.mul_le_mul_left 2 hSumChildrenCards
        have hWeighted :
            (∑ C ∈ children, (2 * C.card - 1)) + children.card =
              2 * (∑ C ∈ children, C.card) := by
          simpa using sum_two_mul_card_sub_one_add_card children hChildNonempty
        omega
      have hEraseBound : (T.erase R).card ≤ 2 * R.card - 2 := by
        -- Summing the branch bounds gives the desired estimate for the erased family.
        calc
          (T.erase R).card = ∑ C ∈ children, (branch C).card := hEraseCard
          _ ≤ ∑ C ∈ children, (2 * C.card - 1) := hBranchBoundSum
          _ ≤ 2 * R.card - 2 := hWeightedBound
      have hCard := Finset.card_erase_add_one hroot
      have hRCardPos : 1 ≤ R.card := hR.card_pos
      have hTwoRCardPos : 2 ≤ 2 * R.card := by
        omega
      calc
        T.card = (T.erase R).card + 1 := by omega
        _ ≤ (2 * R.card - 2) + 1 := Nat.add_le_add_right hEraseBound 1
        _ = 2 * R.card - 1 := by
          omega

/-- In a laminar family of subsets of `N` with a maximal nonempty member, erasing `∅`
leaves at most `2 * N.card - 1` members. -/
private lemma laminarEraseEmpty_card_le_two_mul_card_sub_one_of_nonemptyRoots
    (N : Finset V)
    (𝒮 : Finset (Finset V))
    (hRoots : (maximal_nonempty_members 𝒮).Nonempty)
    (h𝒮N : ∀ ⦃S : Finset V⦄, S ∈ 𝒮 → S ⊆ N)
    (h𝒮 : Finset.IsLaminar 𝒮) :
    (𝒮.erase ∅).card ≤ 2 * N.card - 1 := by
  classical
  let roots : Finset (Finset V) := maximal_nonempty_members 𝒮
  let branch : Finset V → Finset (Finset V) := fun R ↦ (𝒮.erase ∅).filter (fun S ↦ S ⊆ R)
  have hRoots' : roots.Nonempty := by
    simpa [roots] using hRoots
  rcases maximal_nonempty_members_biUnion_eq_erase_empty (𝒮 := 𝒮) h𝒮 with
    ⟨hDecomp, hPairwise, _⟩
  have hEraseCard :
      (𝒮.erase ∅).card = ∑ R ∈ roots, (branch R).card := by
    -- Rewrite the nonempty part of the family as the disjoint union of its top-level rooted
    -- components.
    calc
      (𝒮.erase ∅).card = (roots.biUnion branch).card := by
        simpa [roots, branch] using congrArg Finset.card hDecomp
      _ = ∑ R ∈ roots, (branch R).card := by
        simpa [roots, branch] using
          (Finset.card_biUnion (s := roots) (t := branch) (by simpa [roots, branch] using hPairwise))
  have hRootCards : ∑ R ∈ roots, R.card ≤ N.card := by
    -- The top-level roots are disjoint subsets of the ground set `N`.
    simpa [roots] using sum_card_maximal_nonempty_members_le_card N 𝒮 h𝒮N h𝒮
  have hBranchBound :
      ∀ R ∈ roots, (branch R).card ≤ 2 * R.card - 1 := by
    intro R hR
    have hRmem : R ∈ maximal_nonempty_members 𝒮 := by
      simpa [roots] using hR
    have hRNonempty : R.Nonempty := by
      -- Top-level roots are nonempty because they come from `𝒮.erase ∅`.
      exact Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 (Finset.mem_filter.1 hRmem).1).1
    have hRInBranch : R ∈ branch R := by
      -- Each root lies in its own rooted branch.
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hRmem).1, subset_rfl⟩
    have hBranchSub : ∀ ⦃S : Finset V⦄, S ∈ branch R → S ⊆ R := by
      -- Branch members are defined by containment in the corresponding root.
      intro S hS
      exact (Finset.mem_filter.1 hS).2
    have hBranchEmpty : ∅ ∉ branch R := by
      -- Erasing `∅` at the top removes it from every branch as well.
      intro hEmptyBranch
      exact (Finset.mem_erase.1 (Finset.mem_filter.1 hEmptyBranch).1).1 rfl
    have hBranchLam : Finset.IsLaminar (branch R) := by
      -- Laminarity again restricts to the branch.
      intro S U hS hU hInt
      exact h𝒮
        ((Finset.mem_erase.1 (Finset.mem_filter.1 hS).1).2)
        ((Finset.mem_erase.1 (Finset.mem_filter.1 hU).1).2)
        hInt
    have hBranchContained : ∀ ⦃S : Finset V⦄, S ∈ branch R → S ⊆ R := by
      intro S hS
      exact hBranchSub hS
    -- Apply the rooted counting lemma to each top-level component.
    exact rootedLaminarSubsetFamily_card_le_two_mul_card_sub_one
      (R := R) (T := branch R) hRNonempty hRInBranch hBranchContained hBranchEmpty hBranchLam
  have hRootNonempty :
      ∀ R ∈ roots, R.Nonempty := by
    intro R hR
    have hRmem : R ∈ maximal_nonempty_members 𝒮 := by
      simpa [roots] using hR
    exact Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 (Finset.mem_filter.1 hRmem).1).1
  have hBranchBoundSum :
      ∑ R ∈ roots, (branch R).card ≤ ∑ R ∈ roots, (2 * R.card - 1) := by
    -- Summing the rooted bounds over all roots controls the whole nonempty family.
    refine Finset.sum_le_sum ?_
    intro R hR
    exact hBranchBound R hR
  have hWeightedBound :
      ∑ R ∈ roots, (2 * R.card - 1) ≤ 2 * N.card - 1 := by
    -- The disjoint root sizes sum to at most `|N|`, and there is at least one root.
    have hTwice : 2 * (∑ R ∈ roots, R.card) ≤ 2 * N.card :=
      Nat.mul_le_mul_left 2 hRootCards
    have hWeighted :
        (∑ R ∈ roots, (2 * R.card - 1)) + roots.card =
          2 * (∑ R ∈ roots, R.card) := by
      simpa using sum_two_mul_card_sub_one_add_card roots hRootNonempty
    have hRootsCardPos : 1 ≤ roots.card := hRoots'.card_pos
    omega
  calc
    (𝒮.erase ∅).card = ∑ R ∈ roots, (branch R).card := hEraseCard
    _ ≤ ∑ R ∈ roots, (2 * R.card - 1) := hBranchBoundSum
    _ ≤ 2 * N.card - 1 := hWeightedBound

/-- A laminar family of subsets of a nonempty finite set has cardinality at most
twice the cardinality of the ground set. -/
theorem IsLaminar.card_le_two_mul_card
    (N : Finset V)
    (hN : N.Nonempty)
    (𝒮 : Finset (Finset V))
    (h𝒮N : ∀ ⦃S : Finset V⦄, S ∈ 𝒮 → S ⊆ N)
    (h𝒮 : Finset.IsLaminar 𝒮) :
    𝒮.card ≤ 2 * N.card := by
  classical
  let roots : Finset (Finset V) := maximal_nonempty_members 𝒮
  by_cases hRoots : roots.Nonempty
  · -- Once the nonempty part splits into rooted components, each component is
    -- controlled by the rooted lemma and `∅` contributes at most one extra family member.
    have hEraseBound : (𝒮.erase ∅).card ≤ 2 * N.card - 1 := by
      simpa [roots] using
        laminarEraseEmpty_card_le_two_mul_card_sub_one_of_nonemptyRoots N 𝒮
          (by simpa [roots] using hRoots) h𝒮N h𝒮
    by_cases hEmpty : ∅ ∈ 𝒮
    · -- If `∅ ∈ 𝒮`, add it back after bounding the nonempty part.
      have hCard := Finset.card_erase_add_one hEmpty
      have hNCardPos : 1 ≤ N.card := hN.card_pos
      have hTwoNCardPos : 1 ≤ 2 * N.card := by
        omega
      calc
        𝒮.card = (𝒮.erase ∅).card + 1 := by omega
        _ ≤ (2 * N.card - 1) + 1 := Nat.add_le_add_right hEraseBound 1
        _ = 2 * N.card := Nat.sub_add_cancel hTwoNCardPos
    · -- Otherwise `𝒮 = 𝒮.erase ∅`, so the sharper bound already suffices.
      have hCard : 𝒮.card = (𝒮.erase ∅).card := by
        simp [Finset.erase_eq_of_notMem hEmpty]
      calc
        𝒮.card = (𝒮.erase ∅).card := hCard
        _ ≤ 2 * N.card - 1 := hEraseBound
        _ ≤ 2 * N.card := by omega
  · have hRootsEmpty : roots = ∅ := Finset.not_nonempty_iff_eq_empty.1 hRoots
    rcases maximal_nonempty_members_biUnion_eq_erase_empty (𝒮 := 𝒮) h𝒮 with ⟨hDecomp, _, _⟩
    have hEraseEmpty : 𝒮.erase ∅ = ∅ := by
      -- With no maximal nonempty root, there are no nonempty family members at all.
      simpa [roots, hRootsEmpty] using hDecomp
    by_cases hEmpty : ∅ ∈ 𝒮
    · -- The family is then exactly `{∅}`.
      have hEraseCard : (𝒮.erase ∅).card = 0 := by
        simp [hEraseEmpty]
      have hCard := Finset.card_erase_add_one hEmpty
      have hNCardPos : 1 ≤ N.card := hN.card_pos
      omega
    · -- If even `∅` is absent, the family is empty.
      have hCard : 𝒮.card = 0 := by
        simpa [Finset.erase_eq_of_notMem hEmpty] using congrArg Finset.card hEraseEmpty
      omega

end Finset
