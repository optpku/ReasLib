/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Independence of disjoint coordinate blocks

Pairwise disjoint blocks of an independent family generate independent
cylinder classes and independent sigma-algebras. For a measurable
independent family of random variables, the tuples formed from disjoint
blocks are therefore independent. In particular, disjoint adjacent
pairs from an independent sequence are independent, and for real-valued
coordinates their pairwise differences are independent as well.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

universe u v w w'

section DisjointBlocks

variable {Ω : Type u} {κ : Type v} {ι : Type w}

/-- The intersection of two cylinder sets over disjoint coordinate blocks belongs to the
cylinder class over their union. -/
private lemma inter_mem_piiUnionInter_of_disjoint (π : ι → Set (Set Ω))
    {S T : Set ι} {s t : Set Ω}
    (hST : Disjoint S T) (hs : s ∈ piiUnionInter π S) (ht : t ∈ piiUnionInter π T) :
    s ∩ t ∈ piiUnionInter π (S ∪ T) := by
  classical
  rcases hs with ⟨ps, hps, f, hf, hs_eq⟩
  rcases ht with ⟨pt, hpt, g, hg, ht_eq⟩
  have hpspt : Disjoint ps pt := by
    refine Finset.disjoint_left.mpr ?_
    intro i hip hit
    exact Set.disjoint_left.mp hST (hps hip) (hpt hit)
  let u : Finset ι := ps ∪ pt
  refine ⟨u, ?_, fun i ↦ if i ∈ ps then f i else g i, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact Or.inl (hps hi)
    · exact Or.inr (hpt hi)
  · intro i hi
    have hi' : i ∈ ps ∨ i ∈ pt := by
      simpa [u] using hi
    by_cases hip : i ∈ ps
    · simpa [hip] using hf i hip
    · have hit : i ∈ pt := by
        simpa [hip] using hi'
      simpa [hip] using hg i hit
  · rw [hs_eq, ht_eq]
    ext x
    suffices
        (∀ i, i ∈ ps ∪ pt → x ∈ if i ∈ ps then f i else g i) ↔
          ((∀ i ∈ ps, x ∈ f i) ∧ ∀ i ∈ pt, x ∈ g i) by
      simpa [u, Finset.mem_union, Set.mem_inter_iff, Set.mem_iInter] using this.symm
    constructor
    · intro hx
      constructor
      · intro i hi
        have hxi : x ∈ if i ∈ ps then f i else g i := hx i (Finset.mem_union_left pt hi)
        simpa [hi] using hxi
      · intro i hi
        have hni : i ∉ ps := fun hip ↦ Finset.disjoint_left.mp hpspt hip hi
        have hxi : x ∈ if i ∈ ps then f i else g i := hx i (Finset.mem_union_right ps hi)
        simpa [hni] using hxi
    · intro hx i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · simpa [hi] using hx.1 i hi
      · have hni : i ∉ ps := fun hip ↦ Finset.disjoint_left.mp hpspt hip hi
        simpa [hni] using hx.2 i hi

/-- A finite intersection of cylinder sets from pairwise disjoint blocks belongs to the
cylinder class over the union of the chosen blocks. -/
private lemma biInter_mem_piiUnionInter_iUnion_blocks (π : ι → Set (Set Ω)) (I : κ → Set ι)
    (h_disjoint : Pairwise fun k l ↦ Disjoint (I k) (I l)) (S : Finset κ) {B : κ → Set Ω}
    (hB : ∀ k, k ∈ S → B k ∈ piiUnionInter π (I k)) :
    (⋂ k ∈ S, B k) ∈ piiUnionInter π (⋃ k ∈ (S : Set κ), I k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      -- The empty block intersection is `univ`, realized by the empty coordinate support.
      refine ⟨∅, ?_, fun _ ↦ univ, ?_, ?_⟩
      · simp
      · intro i hi
        exact False.elim (Finset.notMem_empty i hi)
      · simp
  | @insert a S haS ih =>
      have hBa : B a ∈ piiUnionInter π (I a) := hB a (Finset.mem_insert_self a S)
      have hBS : ∀ k, k ∈ S → B k ∈ piiUnionInter π (I k) := by
        intro k hk
        exact hB k (Finset.mem_insert_of_mem hk)
      have hrest :
          (⋂ k ∈ S, B k) ∈ piiUnionInter π (⋃ k ∈ (S : Set κ), I k) :=
        ih hBS
      have hdisj_rest : Disjoint (I a) (⋃ k ∈ (S : Set κ), I k) := by
        refine Set.disjoint_left.mpr ?_
        intro i hiA hiS
        rcases mem_iUnion.1 hiS with ⟨k, hiS⟩
        rcases mem_iUnion.1 hiS with ⟨hk, hik⟩
        exact Set.disjoint_left.mp (h_disjoint fun h ↦ haS (by simpa [h] using hk)) hiA hik
      -- We combine the new block cylinder with the already-grouped remainder block.
      simpa only [Finset.mem_coe, Finset.set_biInter_insert, Finset.set_biUnion_insert] using
        inter_mem_piiUnionInter_of_disjoint (π := π) hdisj_rest hBa hrest

variable [MeasurableSpace Ω]

/-- For jointly independent event classes `π`, the classes of finite intersections of events
from each of the pairwise disjoint blocks `I k` are jointly independent. -/
theorem iIndepSets.piiUnionInter {π : ι → Set (Set Ω)} {μ : Measure Ω}
    (h_indep : iIndepSets π μ) (I : κ → Set ι)
    (h_disjoint : Pairwise fun k l ↦ Disjoint (I k) (I l)) :
    iIndepSets (fun k ↦ _root_.piiUnionInter π (I k)) μ := by
  rw [iIndepSets_iff]
  intro S B hB
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa using (h_indep.isProbabilityMeasure.measure_univ : μ univ = 1)
  | @insert a S haS ih =>
      have hBS : ∀ k, k ∈ S → B k ∈ _root_.piiUnionInter π (I k) := by
        intro k hk
        exact hB k (Finset.mem_insert_of_mem hk)
      have hrest_mem :
          (⋂ k ∈ S, B k) ∈ _root_.piiUnionInter π (⋃ k ∈ (S : Set κ), I k) :=
        biInter_mem_piiUnionInter_iUnion_blocks π I h_disjoint S hBS
      have hdisj_rest : Disjoint (I a) (⋃ k ∈ (S : Set κ), I k) := by
        refine Set.disjoint_left.mpr ?_
        intro i hiA hiS
        rcases mem_iUnion.1 hiS with ⟨k, hiS⟩
        rcases mem_iUnion.1 hiS with ⟨hk, hik⟩
        exact Set.disjoint_left.mp (h_disjoint fun h ↦ haS (by simpa [h] using hk)) hiA hik
      have hpair :
          IndepSets (_root_.piiUnionInter π (I a))
            (_root_.piiUnionInter π (⋃ k ∈ (S : Set κ), I k)) μ :=
        indepSets_piiUnionInter_of_disjoint h_indep hdisj_rest
      have hrest_measure :
          μ (⋂ k ∈ S, B k) = ∏ k ∈ S, μ (B k) :=
        ih hBS
      -- The inductive step factors off the new block and uses the block-vs-rest independence.
      rw [Finset.set_biInter_insert, Finset.prod_insert haS]
      calc
        μ (B a ∩ ⋂ k ∈ S, B k)
            = μ (B a) * μ (⋂ k ∈ S, B k) := by
                exact
                  (IndepSets_iff _ _ _).1 hpair _ _ (hB a (Finset.mem_insert_self a S)) hrest_mem
        _ = μ (B a) * ∏ k ∈ S, μ (B k) := by rw [hrest_measure]

/-- Joint independence of the block cylinder π-systems implies joint independence of the joins
of the coordinate σ-algebras over each block, provided each lies under the ambient space. -/
private lemma iIndep_iSup_of_iIndepSets_piiUnionInter_measurable_blocks (μ : Measure Ω)
    (m : ι → MeasurableSpace Ω) (I : κ → Set ι)
    (h_le : ∀ j, m j ≤ ‹MeasurableSpace Ω›)
    (h_block :
      iIndepSets
        (fun k ↦ piiUnionInter (fun j ↦ {s | MeasurableSet[m j] s}) (I k))
        μ) :
    iIndep (fun k ↦ ⨆ j ∈ I k, m j) μ := by
  -- Once every block σ-algebra lives under the ambient measurable space, the standard
  -- π-system extension theorem upgrades block-cylinder independence in one step.
  exact ProbabilityTheory.iIndepSets.iIndep
    (μ := μ)
    (m := fun k ↦ ⨆ j ∈ I k, m j)
    (fun k ↦ iSup₂_le fun j _ ↦ h_le j)
    (fun k ↦ piiUnionInter (fun j ↦ {s | MeasurableSet[m j] s}) (I k))
    (fun k ↦
      isPiSystem_piiUnionInter
        _
        (fun j ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m j))
        _)
    (fun k ↦ (generateFrom_piiUnionInter_measurableSet m (I k)).symm)
    h_block

/-- The joins of a jointly independent family of sub-σ-algebras `m` over pairwise
disjoint blocks `I k` are jointly independent. -/
theorem iIndep.biSup {m : ι → MeasurableSpace Ω} {μ : Measure Ω}
    (hm : iIndep m μ) (I : κ → Set ι)
    (h_disjoint : Pairwise fun k l ↦ Disjoint (I k) (I l))
    (h_le : ∀ j, m j ≤ ‹MeasurableSpace Ω›) :
    iIndep (fun k ↦ ⨆ j ∈ I k, m j) μ :=
  iIndep_iSup_of_iIndepSets_piiUnionInter_measurable_blocks μ m I h_le
    (hm.iIndepSets'.piiUnionInter I h_disjoint)

variable {β : ι → Type w'} [mβ : ∀ i, MeasurableSpace (β i)]

/-- For a jointly independent family of measurable random variables `X` and pairwise
disjoint index blocks `I k`, the block σ-algebras
`σ(X j | j ∈ I k) = ⨆ j ∈ I k, (mβ j).comap (X j)` are jointly independent. -/
theorem iIndepFun.biSup_comap (μ : Measure Ω) (X : ∀ i, Ω → β i)
    (I : κ → Set ι) (h_disjoint : Pairwise fun k l ↦ Disjoint (I k) (I l))
    (hX : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i)) :
    iIndep (fun k ↦ ⨆ j ∈ I k, (mβ j).comap (X j)) μ :=
  hX.iIndep.biSup I h_disjoint (fun j ↦ (hX_meas j).comap_le)

/-- Grouping a jointly independent family of measurable random variables `X` over pairwise
disjoint index blocks `I k` gives a jointly independent family of block random variables. -/
theorem iIndepFun_block_of_pairwise_disjoint_blocks (μ : Measure Ω) (X : ∀ i, Ω → β i)
    (I : κ → Set ι) (h_disjoint : Pairwise fun k l ↦ Disjoint (I k) (I l))
    (hX : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i)) :
    iIndepFun (fun k ω (j : I k) ↦ X j ω) μ := by
  rw [iIndepFun_iff_iIndep]
  -- The pullback of each block product σ-algebra is the join of its coordinate pullbacks.
  have hcomap (k : κ) :
      MeasurableSpace.comap (fun ω (j : I k) ↦ X j ω) inferInstance =
        ⨆ j ∈ I k, (mβ j).comap (X j) := by
    rw [MeasurableSpace.comap_process_pi]
    exact iSup_subtype'' (I k) (fun j ↦ (mβ j).comap (X j))
  simpa only [hcomap] using iIndepFun.biSup_comap μ X I h_disjoint hX hX_meas

end DisjointBlocks

section AdjacentPairs

/-- The two-point blocks `{2 * n + 1, 2 * n + 2}` are pairwise disjoint. -/
private lemma adjacentTwoPointBlocksPairwiseDisjoint :
    Pairwise fun m n ↦
      Disjoint ({2 * m + 1, 2 * m + 2} : Set ℕ) ({2 * n + 1, 2 * n + 2} : Set ℕ) := by
  intro m n hmn
  -- Two different adjacent blocks cannot share either their odd or even endpoint.
  refine Set.disjoint_left.mpr ?_
  intro k hk hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk hm
  rcases hk with hk | hk <;> rcases hm with hm | hm <;> omega

/-- The even endpoint belongs to its adjacent two-point block. -/
private lemma mem_adjacentTwoPointBlock_even (n : ℕ) :
    2 * n + 2 ∈ ({2 * n + 1, 2 * n + 2} : Set ℕ) := by
  simp

/-- The odd endpoint belongs to its adjacent two-point block. -/
private lemma mem_adjacentTwoPointBlock_odd (n : ℕ) :
    2 * n + 1 ∈ ({2 * n + 1, 2 * n + 2} : Set ℕ) := by
  simp

/-- Evaluate a function on an adjacent two-point block at its even and odd endpoints,
in that order. -/
private def adjacentBlockToPair (α : Type v) (n : ℕ) :
    ({j // j ∈ ({2 * n + 1, 2 * n + 2} : Set ℕ)} → α) → α × α :=
  fun f ↦
    (f ⟨2 * n + 2, mem_adjacentTwoPointBlock_even n⟩,
      f ⟨2 * n + 1, mem_adjacentTwoPointBlock_odd n⟩)

/-- Reading the even and odd coordinates from a two-point block is measurable. -/
private lemma measurableAdjacentBlockToPair (α : Type v) [MeasurableSpace α] (n : ℕ) :
    Measurable (adjacentBlockToPair α n) := by
  -- Each coordinate is evaluation at one endpoint of the two-point block.
  exact Measurable.prodMk (measurable_pi_apply _) (measurable_pi_apply _)

/-- For a jointly independent sequence `X` of measurable functions, the adjacent ordered
pairs `(X (2 * n + 2), X (2 * n + 1))`, formed pointwise, are jointly independent. -/
theorem iIndepFun.prodMk_adjacent
    {Ω : Type u} [MeasurableSpace Ω] {α : Type v} [MeasurableSpace α]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX_indep : iIndepFun X μ) (hX_meas : ∀ n, Measurable (X n)) :
    iIndepFun (fun n ω ↦ (X (2 * n + 2) ω, X (2 * n + 1) ω)) μ := by
  let I : ℕ → Set ℕ := fun n ↦ ({2 * n + 1, 2 * n + 2} : Set ℕ)
  have h_disjoint : Pairwise fun m n ↦ Disjoint (I m) (I n) :=
    adjacentTwoPointBlocksPairwiseDisjoint
  have h_blocks : iIndepFun (fun n ω (j : I n) ↦ X j ω) μ :=
    iIndepFun_block_of_pairwise_disjoint_blocks μ X I h_disjoint hX_indep hX_meas
  exact h_blocks.comp (adjacentBlockToPair α) (measurableAdjacentBlockToPair α)

/-- For a jointly independent sequence `X` of measurable real-valued functions, the
adjacent differences `X (2 * n + 2) - X (2 * n + 1)`, taken pointwise, are jointly independent. -/
theorem iIndepFun.adjacent_pair_sub
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (hX_indep : iIndepFun X μ) :
    iIndepFun (fun n ω ↦ X (2 * n + 2) ω - X (2 * n + 1) ω) μ := by
  -- Postcompose the independent pairs with measurable subtraction of their projections.
  exact (hX_indep.prodMk_adjacent hX_meas).comp
    (fun _ (p : ℝ × ℝ) ↦ p.1 - p.2) (fun _ ↦ measurable_fst.sub measurable_snd)

end AdjacentPairs

end ProbabilityTheory
