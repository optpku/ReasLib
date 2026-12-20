/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.CutWeight
public import ReasLib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image

/-!
# Odd-cycle hitting sets and maximum cuts

An odd-cycle hitting set is a set of graph edges that meets every odd cycle.
Such a set is feasible exactly when the remaining edges lie in a cut. The
objective for a finite graph is the total weight of the selected edges.

For nonnegative edge weights, the least attained hitting-set weight equals the
total edge weight minus the greatest attained cut weight.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 2.4.4.
-/

open scoped BigOperators

public section

namespace SimpleGraph.OddCycleHittingSet

universe u

variable {V : Type u}

/-- An edge set `H` is feasible for the odd-cycle hitting-set formulation on `G` when it is
contained in `G.edgeSet` and meets every odd cycle of `G`. -/
def feasible (G : SimpleGraph V) (H : Set (Sym2 V)) : Prop :=
  H ⊆ G.edgeSet ∧
    ∀ u : V, ∀ p : G.Walk u u, p.IsCycle → Odd p.length → ∃ e, e ∈ p.edges ∧ e ∈ H

/-- Membership in `feasible G H` means that `H` is an edge subset of `G` meeting every odd cycle. -/
theorem feasible_iff
    {G : SimpleGraph V} {H : Set (Sym2 V)} :
    feasible G H ↔
      H ⊆ G.edgeSet ∧
        ∀ u : V, ∀ p : G.Walk u u, p.IsCycle → Odd p.length → ∃ e, e ∈ p.edges ∧ e ∈ H := by
  rfl

/-- The weighted objective of the odd-cycle hitting-set formulation, obtained by summing `w` over
the selected graph edges in `H`. -/
noncomputable def objective
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (H : Set (Sym2 V)) : ℝ := by
  classical
  exact (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ H).sum w

/-- `objective G w H` is the sum of `w` over the edges of `G` that lie in `H`. -/
theorem objective_def
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (H : Set (Sym2 V)) :
    objective G w H =
      (by
        classical
        exact (Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ H).sum w) := by
  rfl

/-- The objective values attained by feasible odd-cycle hitting sets of `G`. -/
def objectiveValues
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) : Set ℝ :=
  objective G w '' {H | feasible G H}

/-- Membership in `objectiveValues G w` means that some feasible odd-cycle hitting set attains
that value. -/
theorem mem_objectiveValues_iff
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} {z : ℝ} :
    z ∈ objectiveValues G w ↔
      ∃ H : Set (Sym2 V), feasible G H ∧ objective G w H = z := by
  constructor
  · intro hz
    rcases hz with ⟨H, hH, rfl⟩
    exact ⟨H, hH, rfl⟩
  · rintro ⟨H, hH, rfl⟩
    exact ⟨H, hH, rfl⟩

/-- `H` is optimal for the odd-cycle hitting-set formulation when it is feasible and has minimum
objective value among all feasible odd-cycle hitting sets. -/
def IsOptimal
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (H : Set (Sym2 V)) : Prop :=
  feasible G H ∧ ∀ H' : Set (Sym2 V), feasible G H' → objective G w H ≤ objective G w H'

/-- Unfolding characterization of optimality for the odd-cycle hitting-set formulation. -/
theorem isOptimal_iff
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} {H : Set (Sym2 V)} :
    IsOptimal G w H ↔
      feasible G H ∧
        ∀ H' : Set (Sym2 V), feasible G H' → objective G w H ≤ objective G w H' := by
  rfl


/-- An edge family is contained in a cut exactly when its complement in `G.edgeSet` is a feasible odd-cycle hitting set. -/
theorem existsCutContainingEdgeSetIffFeasibleEdgeSetDiff {V : Type u}
    (G : SimpleGraph V) (F : Set (Sym2 V)) (hF : F ⊆ G.edgeSet) :
    (∃ S : Set V, F ⊆ (G.between S Sᶜ).edgeSet) ↔ feasible G (G.edgeSet \ F) := by
  constructor
  · intro hCut
    -- If all cycle edges lay in `F`, they would form an odd closed walk in the bipartite graph
    -- `fromEdgeSet F`, which is impossible.
    have hBip := (existsCutContainingEdgeSetIffIsBipartiteFromEdgeSet G F hF).mp hCut
    have hEven := (SimpleGraph.two_colorable_iff_forall_loop_even.mp hBip)
    rw [feasible_iff]
    constructor
    · exact Set.sdiff_subset
    · intro u p hpCycle hpOdd
      classical
      by_contra hNoEdge
      have hAllInF : ∀ e, e ∈ p.edges → e ∈ F := by
        intro e he
        by_contra heNotF
        exact hNoEdge ⟨e, he, ⟨p.edges_subset_edgeSet he, heNotF⟩⟩
      have hpInFrom : ∀ e, e ∈ p.edges → e ∈ (SimpleGraph.fromEdgeSet F).edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | h v w =>
            apply (SimpleGraph.fromEdgeSet F).mem_edgeSet.mpr
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨hAllInF _ he, G.ne_of_adj (p.edges_subset_edgeSet he)⟩
      let pF : (SimpleGraph.fromEdgeSet F).Walk u u :=
        p.transfer (SimpleGraph.fromEdgeSet F) hpInFrom
      have hpEven : Even pF.length := hEven u pF
      have hpOdd' : Odd pF.length := by
        simpa [pF, p.length_transfer hpInFrom] using hpOdd
      rcases hpEven with ⟨k, hk⟩
      rcases hpOdd' with ⟨l, hl⟩
      omega
  · intro hFeasible
    rw [feasible_iff] at hFeasible
    have hFromLe : SimpleGraph.fromEdgeSet F ≤ G := by
      rw [SimpleGraph.fromEdgeSet_le]
      exact Set.Subset.trans Set.sdiff_subset hF
    have hCycleEven :
        ∀ u : V, ∀ p : (SimpleGraph.fromEdgeSet F).Walk u u, p.IsCycle → Even p.length := by
      intro u p hpCycle
      -- Map a cycle in `fromEdgeSet F` back to `G`; feasibility forces an odd one to meet the
      -- complement `G.edgeSet \ F`, but all of its edges still lie in `F`.
      by_contra hpEven
      have hpOdd : Odd p.length := Nat.not_even_iff_odd.mp hpEven
      have hpLenMap : (p.mapLe hFromLe).length = p.length := by
        simpa [SimpleGraph.Walk.mapLe] using
          (SimpleGraph.Walk.length_map (f := SimpleGraph.Hom.ofLE hFromLe) (p := p))
      have hpOddMap : Odd (p.mapLe hFromLe).length := by
        rw [hpLenMap]
        exact hpOdd
      rcases hFeasible.2 u (p.mapLe hFromLe) (hpCycle.mapLe hFromLe) hpOddMap with
        ⟨e, heEdge, heDiff⟩
      have heEdge' : e ∈ p.edges := by
        simpa [p.edges_mapLe_eq_edges hFromLe] using heEdge
      have heFrom : e ∈ (SimpleGraph.fromEdgeSet F).edgeSet := p.edges_subset_edgeSet heEdge'
      have heInF : e ∈ F := by
        rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at heFrom
        exact heFrom.1
      exact heDiff.2 heInF
    have hEvenLoops :
        ∀ u : V, ∀ p : (SimpleGraph.fromEdgeSet F).Walk u u, Even p.length :=
      evenLengthClosedWalkOfCycleEven (SimpleGraph.fromEdgeSet F) hCycleEven
    have hBip : (SimpleGraph.fromEdgeSet F).IsBipartite :=
      (SimpleGraph.two_colorable_iff_forall_loop_even).2 hEvenLoops
    exact (existsCutContainingEdgeSetIffIsBipartiteFromEdgeSet G F hF).2 hBip

/-- An edge subset of a graph is contained in a cut exactly when every odd cycle
contains an edge outside that subset. -/
theorem existsCutContainingEdgeSetIffForallOddCycleHasEdgeOutside {V : Type u}
    (G : SimpleGraph V) (F : Set (Sym2 V)) (hF : F ⊆ G.edgeSet) :
    (∃ S : Set V, F ⊆ (G.between S Sᶜ).edgeSet) ↔
      ∀ u : V, ∀ p : G.Walk u u, p.IsCycle → Odd p.length → ∃ e, e ∈ p.edges ∧ e ∉ F := by
  rw [existsCutContainingEdgeSetIffFeasibleEdgeSetDiff G F hF, feasible_iff]
  constructor
  · intro h u p hpCycle hpOdd
    rcases h.2 u p hpCycle hpOdd with ⟨e, heEdge, heDiff⟩
    exact ⟨e, heEdge, heDiff.2⟩
  · intro h
    refine ⟨Set.sdiff_subset, ?_⟩
    intro u p hpCycle hpOdd
    rcases h u p hpCycle hpOdd with ⟨e, heEdge, heNotF⟩
    exact ⟨e, heEdge, ⟨p.edges_subset_edgeSet heEdge, heNotF⟩⟩

/-- An edge set `H` is a feasible odd-cycle hitting set in `G` iff it is an
edge subset of `G` and its complement inside `G.edgeSet` is contained in a cut edge set. -/
theorem feasible_iff_edgeSet_diff_subset_cut {V : Type u}
    (G : SimpleGraph V) (H : Set (Sym2 V)) :
    feasible G H ↔
      H ⊆ G.edgeSet ∧ ∃ S : Set V, G.edgeSet \ H ⊆ (G.between S Sᶜ).edgeSet := by
  have hEdgeSetDiffDiff (hH : H ⊆ G.edgeSet) : G.edgeSet \ (G.edgeSet \ H) = H := by
    ext e
    constructor
    · intro he
      by_contra heH
      exact he.2 ⟨he.1, heH⟩
    · intro heH
      exact ⟨hH heH, fun heDiff ↦ heDiff.2 heH⟩
  constructor
  · intro hFeasible
    rcases feasible_iff.mp hFeasible with ⟨hH, hMeetOddCycles⟩
    refine ⟨hH, ?_⟩
    exact
      (existsCutContainingEdgeSetIffFeasibleEdgeSetDiff G (G.edgeSet \ H) Set.sdiff_subset).2
        (by
          simpa [hEdgeSetDiffDiff hH] using
            (feasible_iff.mpr ⟨hH, hMeetOddCycles⟩))
  · rintro ⟨hH, S, hDiffSubset⟩
    have hFeasibleDiff : feasible G (G.edgeSet \ (G.edgeSet \ H)) :=
      (existsCutContainingEdgeSetIffFeasibleEdgeSetDiff G (G.edgeSet \ H) Set.sdiff_subset).1
        ⟨S, hDiffSubset⟩
    simpa [hEdgeSetDiffDiff hH] using hFeasibleDiff

/-- In a finite graph, a set-valued cut witness can be replaced by a finset witness without
changing the cut containment statement. This helper remains private to the optimization bridge. -/
private theorem existsFinsetCutWitnessOfDiffSubset {V : Type u}
    (G : SimpleGraph V) [Finite V]
    {H : Set (Sym2 V)} {S : Set V}
    (hDiffSubset : G.edgeSet \ H ⊆ (G.between S Sᶜ).edgeSet) :
    ∃ Sfin : Finset V,
      G.edgeSet \ H ⊆ (G.between (Sfin : Set V) ((Sfin : Set V)ᶜ)).edgeSet := by
  classical
  let Sfin : Finset V := S.toFinite.toFinset
  refine ⟨Sfin, ?_⟩
  have hSfin : ((Sfin : Finset V) : Set V) = S := by
    simp [Sfin]
  -- Rewrite the cut determined by the finset witness back to the original set witness.
  simpa [hSfin] using hDiffSubset

/-- enlarging the chosen edge set can only increase the odd-cycle
hitting-set objective when all edge weights are nonnegative. -/
theorem objective_mono_of_nonneg {V : Type u}
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (hw : ∀ e : G.edgeSet, 0 ≤ w e)
    {H K : Set (Sym2 V)} (hHK : H ⊆ K) :
    objective G w H ≤ objective G w K := by
  classical
  -- Compare the two filtered sums on `G.edgeSet` termwise.
  rw [objective_def, objective_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact hHK he
  · intro e _ heNotMem
    exact hw e

/-- if the omitted edges are contained in a cut edge set, then the
complementary cut hitting set has objective at most the objective of the original hitting set. -/
theorem objective_edgeSetDiff_le_of_diff_subset {V : Type u}
    (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (hw : ∀ e : G.edgeSet, 0 ≤ w e)
    {H K : Set (Sym2 V)} (hDiffSubset : G.edgeSet \ H ⊆ K) :
    objective G w (G.edgeSet \ K) ≤ objective G w H := by
  -- Reverse the complement inclusion and reduce to monotonicity.
  have hSubset : G.edgeSet \ K ⊆ H := by
    intro e he
    by_contra heH
    exact he.2 (hDiffSubset ⟨he.1, heH⟩)
  simpa using objective_mono_of_nonneg G w hw hSubset

/-- the sum of the weights of the edges in the cut subgraph
`G.between (S : Set V) ((S : Set V)ᶜ)` agrees with `G.cutWeight w S`. -/
theorem cutEdgeSum_eq_cutWeight {V : Type u}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (S : Finset V) :
    (Finset.univ.filter
        fun e : G.edgeSet ↦
          (e : Sym2 V) ∈ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet).sum w =
      G.cutWeight w S := by
  classical
  -- Rewrite the cut-weight owner as a sum over ordered crossing pairs.
  rw [SimpleGraph.cutWeight_eq_sum_interedges, SimpleGraph.crossingPairs_eq_interedges]
  symm
  refine Finset.sum_bij
    (fun uv huv ↦
      ⟨s(uv.1, uv.2), by
        have huv' : uv.1 ∈ S ∧ uv.2 ∈ SimpleGraph.cutComplement S ∧ G.Adj uv.1 uv.2 := by
          simpa [SimpleGraph.mem_interedges_iff] using huv
        rw [SimpleGraph.mem_edgeSet]
        exact huv'.2.2⟩)
    ?_ ?_ ?_ ?_
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply (G.between (S : Set V) ((S : Set V)ᶜ)).mem_edgeSet.mpr
    rw [SimpleGraph.between_adj]
    rcases (by
      simpa [SimpleGraph.mem_interedges_iff] using huv :
        uv.1 ∈ S ∧ uv.2 ∈ SimpleGraph.cutComplement S ∧ G.Adj uv.1 uv.2) with
      ⟨huS, hvSc, huvAdj⟩
    exact ⟨huvAdj, Or.inl ⟨huS, by simpa [SimpleGraph.cutComplement_eq_sdiff] using hvSc⟩⟩
  · intro uv₁ huv₁ uv₂ huv₂ hEq
    have hEqSym2 : s(uv₁.1, uv₁.2) = s(uv₂.1, uv₂.2) := by
      exact congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at hEqSym2
    rcases (by
      simpa [SimpleGraph.mem_interedges_iff] using huv₁ :
        uv₁.1 ∈ S ∧ uv₁.2 ∈ SimpleGraph.cutComplement S ∧ G.Adj uv₁.1 uv₁.2) with
      ⟨hu₁S, hv₁Sc, _⟩
    rcases (by
      simpa [SimpleGraph.mem_interedges_iff] using huv₂ :
        uv₂.1 ∈ S ∧ uv₂.2 ∈ SimpleGraph.cutComplement S ∧ G.Adj uv₂.1 uv₂.2) with
      ⟨hu₂S, hv₂Sc, _⟩
    rcases hEqSym2 with hdir | hswap
    · exact Prod.ext hdir.1 hdir.2
    · exfalso
      have : uv₁.1 ∉ S := by
        simpa [SimpleGraph.cutComplement_eq_sdiff, hswap.1] using hv₂Sc
      exact this hu₁S
  · intro e he
    rcases e with ⟨e, heG⟩
    induction e using Sym2.ind with
    | h u v =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases (G.between (S : Set V) ((S : Set V)ᶜ)).mem_edgeSet.mp he with
          ⟨huvAdj, hCross | hCross⟩
        · refine ⟨(u, v), ?_, ?_⟩
          · rw [SimpleGraph.mk_mem_interedges_iff]
            refine ⟨hCross.1, ?_, huvAdj⟩
            simpa [SimpleGraph.cutComplement_eq_sdiff] using hCross.2
          · apply Subtype.ext
            rfl
        · refine ⟨(v, u), ?_, ?_⟩
          · rw [SimpleGraph.mk_mem_interedges_iff]
            refine ⟨hCross.2, ?_, huvAdj.symm⟩
            simpa [SimpleGraph.cutComplement_eq_sdiff] using hCross.1
          · apply Subtype.ext
            rw [Sym2.eq_iff]
            exact Or.inr ⟨rfl, rfl⟩
  · intro uv huv
    have huvAdj :
        G.Adj uv.1 uv.2 := by
      exact
        (by
          simpa [SimpleGraph.mem_interedges_iff] using huv :
            uv.1 ∈ S ∧ uv.2 ∈ SimpleGraph.cutComplement S ∧ G.Adj uv.1 uv.2).2.2
    simp [huvAdj]

/-- For a cut side `S`, the objective of the complementary odd-cycle hitting set equals the total
edge weight minus the weight of the cut determined by `S`. -/
theorem objective_edgeSet_diff_cut_eq_totalWeight_sub_cutWeight {V : Type u}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (S : Finset V) :
    objective G w (G.edgeSet \ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet) =
      (∑ e : G.edgeSet, w e) - G.cutWeight w S := by
  classical
  -- Split the total edge-weight sum into cut edges and non-cut edges.
  let p : G.edgeSet → Prop := fun e ↦
    (e : Sym2 V) ∈ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet
  have hSplit :
      (Finset.univ.filter p).sum w + (Finset.univ.filter fun e : G.edgeSet ↦ ¬ p e).sum w =
        ∑ e : G.edgeSet, w e := by
    simpa [p] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ p w)
  calc
    objective G w (G.edgeSet \ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet)
        = (Finset.univ.filter fun e : G.edgeSet ↦ ¬ p e).sum w := by
            -- On `G.edgeSet`, the complement objective is exactly the non-cut filtered sum.
            rw [objective_def]
            congr 1
            ext e
            simp [p, Set.mem_sdiff]
    _ = (∑ e : G.edgeSet, w e) - (Finset.univ.filter p).sum w := by
          rw [eq_sub_iff_add_eq, add_comm]
          exact hSplit
    _ = (∑ e : G.edgeSet, w e) - G.cutWeight w S := by
          simpa [p] using
            congrArg (fun x : ℝ ↦ (∑ e : G.edgeSet, w e) - x)
              (cutEdgeSum_eq_cutWeight G w S)

/-- if the omitted edges of a feasible hitting set lie inside the cut
defined by `S`, then the cut complement gives a lower objective bound. -/
theorem objective_ge_totalWeight_sub_cutWeight_of_feasible {V : Type u}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (hw : ∀ e : G.edgeSet, 0 ≤ w e)
    {H : Set (Sym2 V)} (S : Finset V)
    (hDiffSubset : G.edgeSet \ H ⊆ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet) :
    (∑ e : G.edgeSet, w e) - G.cutWeight w S ≤ objective G w H := by
  -- Compare `H` with the complementary hitting set produced by the cut witness `S`.
  calc
    (∑ e : G.edgeSet, w e) - G.cutWeight w S
        = objective G w (G.edgeSet \ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet) := by
            symm
            exact objective_edgeSet_diff_cut_eq_totalWeight_sub_cutWeight G w S
    _ ≤ objective G w H :=
      objective_edgeSetDiff_le_of_diff_subset G w hw hDiffSubset

/-- every cut determines an attained odd-cycle hitting-set objective
value obtained from the complementary edge family. -/
theorem totalWeight_sub_cutWeight_mem_objectiveValues {V : Type u}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (S : Finset V) :
    ((∑ e : G.edgeSet, w e) - G.cutWeight w S) ∈ objectiveValues G w := by
  have hFeasible :
      feasible G (G.edgeSet \ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet) := by
    refine
      (feasible_iff_edgeSet_diff_subset_cut
        G (G.edgeSet \ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet)).2 ?_
    refine ⟨Set.sdiff_subset, ?_⟩
    refine ⟨(S : Set V), ?_⟩
    intro e he
    by_contra heCut
    exact he.2 ⟨he.1, heCut⟩
  -- Package the complementary cut edge family as an attained objective value.
  refine mem_objectiveValues_iff.2 ?_
  refine ⟨G.edgeSet \ (G.between (S : Set V) ((S : Set V)ᶜ)).edgeSet, hFeasible, ?_⟩
  exact objective_edgeSet_diff_cut_eq_totalWeight_sub_cutWeight G w S

/-- When the edge weights are nonnegative, minimizing the odd-cycle
hitting-set objective is equivalent to maximizing the cut weight: a real number `r` is the least
attained odd-cycle hitting-set objective value exactly when `(∑ e : G.edgeSet, w e) - r` is the
greatest attained cut weight. -/
theorem isLeast_objectiveValues_iff_isGreatest_cutWeight {V : Type u}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (hw : ∀ e : G.edgeSet, 0 ≤ w e) {r : ℝ} :
    IsLeast (objectiveValues G w) r ↔
      IsGreatest {c : ℝ | ∃ S : Finset V, G.cutWeight w S = c} ((∑ e : G.edgeSet, w e) - r) := by
  classical
  constructor
  · intro hr
    rcases hr with ⟨hrMem, hrMin⟩
    rcases mem_objectiveValues_iff.1 hrMem with
      ⟨H, hFeasible, hObj⟩
    rcases (feasible_iff_edgeSet_diff_subset_cut G H).1 hFeasible with
      ⟨_, S, hDiffSubsetSet⟩
    rcases existsFinsetCutWitnessOfDiffSubset G hDiffSubsetSet with
      ⟨Sfin, hDiffSubset⟩
    have hCutObjectiveMem :
        ((∑ e : G.edgeSet, w e) - G.cutWeight w Sfin) ∈ objectiveValues G w :=
      totalWeight_sub_cutWeight_mem_objectiveValues G w Sfin
    have hLower :
        r ≤ (∑ e : G.edgeSet, w e) - G.cutWeight w Sfin :=
      hrMin hCutObjectiveMem
    have hUpper :
        (∑ e : G.edgeSet, w e) - G.cutWeight w Sfin ≤ r := by
      -- The cut witness from feasibility bounds the attained objective value from below.
      calc
        (∑ e : G.edgeSet, w e) - G.cutWeight w Sfin ≤ objective G w H :=
          objective_ge_totalWeight_sub_cutWeight_of_feasible
            G w hw Sfin hDiffSubset
        _ = r := hObj
    have hEq : G.cutWeight w Sfin = (∑ e : G.edgeSet, w e) - r := by
      have hEq' : (∑ e : G.edgeSet, w e) - G.cutWeight w Sfin = r := le_antisymm hUpper hLower
      exact eq_sub_iff_add_eq.mpr <| by
        simpa [add_comm] using (sub_eq_iff_eq_add.mp hEq').symm
    refine ⟨?_, ?_⟩
    · exact ⟨Sfin, hEq⟩
    · intro c hc
      rcases hc with ⟨S, hS⟩
      have hMem :
          ((∑ e : G.edgeSet, w e) - G.cutWeight w S) ∈ objectiveValues G w :=
        totalWeight_sub_cutWeight_mem_objectiveValues G w S
      have hBound : r ≤ (∑ e : G.edgeSet, w e) - G.cutWeight w S := hrMin hMem
      have hCutBound : G.cutWeight w S ≤ (∑ e : G.edgeSet, w e) - r := by
        refine (le_sub_iff_add_le).2 ?_
        simpa [add_comm] using (le_sub_iff_add_le).1 hBound
      simpa [hS] using hCutBound
  · intro hr
    rcases hr with ⟨hrMem, hrMax⟩
    rcases hrMem with ⟨S, hS⟩
    refine ⟨?_, ?_⟩
    · have hMem :
          ((∑ e : G.edgeSet, w e) - G.cutWeight w S) ∈ objectiveValues G w :=
        totalWeight_sub_cutWeight_mem_objectiveValues G w S
      have hEq : (∑ e : G.edgeSet, w e) - G.cutWeight w S = r := by
        exact sub_eq_iff_eq_add.mpr <| by
          simpa [add_comm] using (eq_sub_iff_add_eq.mp hS).symm
      simpa [hEq] using hMem
    · intro r' hr'
      rcases mem_objectiveValues_iff.1 hr' with
        ⟨H, hFeasible, hObj⟩
      rcases (feasible_iff_edgeSet_diff_subset_cut G H).1 hFeasible with
        ⟨_, S, hDiffSubsetSet⟩
      rcases existsFinsetCutWitnessOfDiffSubset G hDiffSubsetSet with
        ⟨Sfin, hDiffSubset⟩
      have hCutMem : G.cutWeight w Sfin ∈ {c : ℝ | ∃ S : Finset V, G.cutWeight w S = c} :=
        ⟨Sfin, rfl⟩
      have hCutBound : G.cutWeight w Sfin ≤ (∑ e : G.edgeSet, w e) - r := hrMax hCutMem
      have hObjBound :
          (∑ e : G.edgeSet, w e) - G.cutWeight w Sfin ≤ r' := by
        -- The same cut witness comparison turns the greatest-cut bound into the least-objective
        -- bound after applying the affine involution `z ↦ totalWeight - z`.
        calc
          (∑ e : G.edgeSet, w e) - G.cutWeight w Sfin ≤ objective G w H :=
            objective_ge_totalWeight_sub_cutWeight_of_feasible
              G w hw Sfin hDiffSubset
          _ = r' := hObj
      have hLower :
          r ≤ (∑ e : G.edgeSet, w e) - G.cutWeight w Sfin := by
        refine (le_sub_iff_add_le).2 ?_
        simpa [add_comm] using (le_sub_iff_add_le).1 hCutBound
      exact le_trans hLower hObjBound

end SimpleGraph.OddCycleHittingSet
