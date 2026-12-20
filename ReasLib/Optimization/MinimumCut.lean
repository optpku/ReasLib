/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Basic.Real.Basic
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.CutCoordinates
public import ReasLib.Combinatorics.SimpleGraph.CutWeight

/-!
# Minimum cuts and spanning-tree covers

A proper cut in a finite simple graph separates two nonempty vertex sets.
The binary edge formulation requires each spanning tree to meet the set of
selected edges. On a connected graph with nonnegative weights, cut indicators
are feasible and every feasible selection contains a cut of no greater
weight. The two formulations therefore have the same least objective value.
The module also proves that taking the lightest minimum source–sink cut
from a fixed source to all other vertices finds a minimum proper cut.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 2.4.
-/

open scoped BigOperators

public section

namespace SimpleGraph
namespace MinimumCut

universe u

variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

section CutObjectiveValues

variable [DecidableEq V]

/-- The objective values attained by proper cuts of `G` with respect to the edge weights `w`. -/
def cutObjectiveValues (w : G.edgeSet → ℝ) : Set ℝ :=
  {r | ∃ S : Finset V, SimpleGraph.IsProperCutSide S ∧ G.cutWeight w S = r}

/-- Membership in `cutObjectiveValues G w` means that some proper cut side of `G` attains the
value `r`. -/
theorem mem_cutObjectiveValues_iff
    {w : G.edgeSet → ℝ} {r : ℝ} :
    r ∈ cutObjectiveValues G w ↔
      ∃ S : Finset V, SimpleGraph.IsProperCutSide S ∧ G.cutWeight w S = r := by
  rfl

/-- The weight of every proper cut side belongs to `cutObjectiveValues G w`. -/
theorem cutWeight_mem_cutObjectiveValues
    (w : G.edgeSet → ℝ) {S : Finset V} (hS : SimpleGraph.IsProperCutSide S) :
    G.cutWeight w S ∈ cutObjectiveValues G w := by
  exact ⟨S, hS, rfl⟩

end CutObjectiveValues

/-- The sum of the edge variables `x` over the edges of the subgraph `T`, viewed inside the
ambient edge coordinates of `G`. -/
noncomputable def treeEdgeSum (x : G.edgeSet → ℝ) (T : G.Subgraph) : ℝ :=
  open scoped Classical in
    ∑ e : G.edgeSet, if e.1 ∈ T.edgeSet then x e else 0

/-- Unfolding equation for `treeEdgeSum`. -/
theorem treeEdgeSum_def
    (x : G.edgeSet → ℝ) (T : G.Subgraph) :
    treeEdgeSum G x T =
      (open scoped Classical in ∑ e : G.edgeSet, if e.1 ∈ T.edgeSet then x e else 0) := by
  rfl

/-- The `0`-`1` spanning-tree-cover constraints for the minimum-cut formulation on `G`. -/
def feasible (x : G.edgeSet → ℝ) : Prop :=
  (∀ T : G.Subgraph, T.spanningCoe.IsTree → 1 ≤ treeEdgeSum G x T) ∧
    ∀ e : G.edgeSet, x e = 0 ∨ x e = 1

/-- Membership in `feasible G x` means that `x` satisfies every spanning-tree covering inequality
and is binary on each edge. -/
theorem feasible_iff
    {x : G.edgeSet → ℝ} :
    feasible G x ↔
      (∀ T : G.Subgraph, T.spanningCoe.IsTree → 1 ≤ treeEdgeSum G x T) ∧
        ∀ e : G.edgeSet, x e = 0 ∨ x e = 1 := by
  rfl

/-- The spanning-tree covering inequality extracted from `feasible G x`. -/
theorem feasible_tree_ge_one
    {x : G.edgeSet → ℝ} (hx : feasible G x)
    {T : G.Subgraph} (hT : T.spanningCoe.IsTree) :
    1 ≤ treeEdgeSum G x T := by
  exact hx.1 T hT

/-- The binary edge-variable condition extracted from `feasible G x`. -/
theorem feasible_binary
    {x : G.edgeSet → ℝ} (hx : feasible G x) (e : G.edgeSet) :
    x e = 0 ∨ x e = 1 := by
  exact hx.2 e

/-- The linear objective of the spanning-tree-cover minimum-cut formulation. -/
def objective (w : G.edgeSet → ℝ) (x : G.edgeSet → ℝ) : ℝ :=
  ∑ e : G.edgeSet, w e * x e

/-- Unfolding equation for `objective`. -/
theorem objective_def
    (w : G.edgeSet → ℝ) (x : G.edgeSet → ℝ) :
    objective G w x = ∑ e : G.edgeSet, w e * x e := by
  rfl

/-- The attainable objective values of the spanning-tree-cover minimum-cut formulation on `G`. -/
def objectiveValues (w : G.edgeSet → ℝ) : Set ℝ :=
  {r | ∃ x : G.edgeSet → ℝ, feasible G x ∧ objective G w x = r}

/-- Membership in `objectiveValues G w` means that some feasible edge assignment attains the value
`r`. -/
theorem mem_objectiveValues_iff
    {w : G.edgeSet → ℝ} {r : ℝ} :
    r ∈ objectiveValues G w ↔
      ∃ x : G.edgeSet → ℝ, feasible G x ∧ objective G w x = r := by
  rfl

section RepeatedSTCuts

variable [DecidableEq V]

private lemma selectedCutWeight_le_of_isProperCutSide
    (w : G.edgeSet → ℝ)
    (s : V)
    (F : ∀ _ : {t : V // t ≠ s}, Finset V)
    (hFmin :
      ∀ t : {t : V // t ≠ s},
        ∀ T : Finset V,
          SimpleGraph.IsSTCutSide s (t : V) T →
            G.cutWeight w (F t) ≤ G.cutWeight w T)
    (tStar : {t : V // t ≠ s})
    (htStar : ∀ t : {t : V // t ≠ s}, G.cutWeight w (F tStar) ≤ G.cutWeight w (F t))
    (T : Finset V)
    (hT : SimpleGraph.IsProperCutSide T) :
    G.cutWeight w (F tStar) ≤ G.cutWeight w T := by
  rw [SimpleGraph.isProperCutSide_iff] at hT
  by_cases hsT : s ∈ T
  · have hExistsOutside : ∃ t : V, t ∉ T := by
      classical
      have hNotAll : ¬ ∀ t : V, t ∈ T := by
        simpa [Finset.eq_univ_iff_forall] using hT.2
      exact Classical.not_forall.mp hNotAll
    obtain ⟨t, ht_notin⟩ := hExistsOutside
    have ht_ne_s : t ≠ s := by
      intro hEq
      apply ht_notin
      simpa [hEq] using hsT
    let tSub : {t : V // t ≠ s} := ⟨t, ht_ne_s⟩
    have hTcut : SimpleGraph.IsSTCutSide s (tSub : V) T := by
      rw [SimpleGraph.isSTCutSide_iff]
      exact ⟨hsT, ht_notin⟩
    calc
      G.cutWeight w (F tStar) ≤ G.cutWeight w (F tSub) := htStar tSub
      _ ≤ G.cutWeight w T := hFmin tSub T hTcut
  · obtain ⟨t, ht_in⟩ := hT.1
    have ht_ne_s : t ≠ s := by
      intro hEq
      apply hsT
      simpa [hEq] using ht_in
    let tSub : {t : V // t ≠ s} := ⟨t, ht_ne_s⟩
    have hCompCut :
        SimpleGraph.IsSTCutSide s (tSub : V) (SimpleGraph.cutComplement T) := by
      rw [SimpleGraph.isSTCutSide_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.cutComplement_eq_sdiff]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsT⟩
      · rw [SimpleGraph.cutComplement_eq_sdiff]
        intro htComp
        exact (Finset.mem_sdiff.mp htComp).2 ht_in
    calc
      G.cutWeight w (F tStar) ≤ G.cutWeight w (F tSub) := htStar tSub
      _ ≤ G.cutWeight w (SimpleGraph.cutComplement T) := hFmin tSub _ hCompCut
      _ = G.cutWeight w T := SimpleGraph.cutWeight_compl G w T

/-- For a finite simple graph, a family of minimum `s,t` cut sides and a minimum member of that
family produce a proper cut side whose weight is no greater than every proper cut side. -/
theorem repeatedSTCuts_returns_minimumProperCut
    (w : G.edgeSet → ℝ)
    (s : V)
    [Fintype V]
    (F : ∀ _ : {t : V // t ≠ s}, Finset V)
    (hFcut : ∀ t : {t : V // t ≠ s}, SimpleGraph.IsSTCutSide s (t : V) (F t))
    (hFmin :
      ∀ t : {t : V // t ≠ s},
        ∀ T : Finset V,
          SimpleGraph.IsSTCutSide s (t : V) T →
            G.cutWeight w (F t) ≤ G.cutWeight w T)
    (tStar : {t : V // t ≠ s})
    (htStar : ∀ t : {t : V // t ≠ s}, G.cutWeight w (F tStar) ≤ G.cutWeight w (F t)) :
    SimpleGraph.IsProperCutSide (F tStar) ∧
      ∀ T : Finset V,
        SimpleGraph.IsProperCutSide T → G.cutWeight w (F tStar) ≤ G.cutWeight w T := by
  refine ⟨(hFcut tStar).isProperCutSide, ?_⟩
  intro T hT
  exact selectedCutWeight_le_of_isProperCutSide G w s F hFmin tStar htStar T hT

/-- The weight returned by repeated minimum `s,t` cuts is least in the proper-cut objective values. -/
theorem repeatedSTCuts_isLeast_cutObjectiveValue
    (w : G.edgeSet → ℝ)
    (s : V)
    [Fintype V]
    (F : ∀ _ : {t : V // t ≠ s}, Finset V)
    (hFcut : ∀ t : {t : V // t ≠ s}, SimpleGraph.IsSTCutSide s (t : V) (F t))
    (hFmin :
      ∀ t : {t : V // t ≠ s},
        ∀ T : Finset V,
          SimpleGraph.IsSTCutSide s (t : V) T →
            G.cutWeight w (F t) ≤ G.cutWeight w T)
    (tStar : {t : V // t ≠ s})
    (htStar : ∀ t : {t : V // t ≠ s}, G.cutWeight w (F tStar) ≤ G.cutWeight w (F t)) :
    IsLeast (SimpleGraph.MinimumCut.cutObjectiveValues G w) (G.cutWeight w (F tStar)) := by
  refine ⟨?_, ?_⟩
  · exact SimpleGraph.MinimumCut.cutWeight_mem_cutObjectiveValues G w
      (hFcut tStar).isProperCutSide
  · intro r hr
    rcases (SimpleGraph.MinimumCut.mem_cutObjectiveValues_iff G).1 hr with
      ⟨T, hT, rfl⟩
    exact (repeatedSTCuts_returns_minimumProperCut G w s F hFcut hFmin tStar htStar).2 T hT

end RepeatedSTCuts

end MinimumCut
end SimpleGraph

namespace SimpleGraph.MinimumCut

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The objective of the cut indicator is the weight of the corresponding cut. -/
theorem objective_cutIndicator_eq_cutWeight
    (w : G.edgeSet → ℝ) (S : Finset V) :
    objective G w (cutIndicator G S) = G.cutWeight w S := by
  rw [objective_def, cutWeight_eq_sum_cutEdges]
  symm
  simpa only [Finset.filter_mem_eq_of_subset (Finset.subset_univ (cutEdges G S)),
    cutIndicator_apply, mul_ite, mul_one, mul_zero] using
    (Finset.sum_filter (s := Finset.univ) (p := fun e ↦ e ∈ cutEdges G S) w)

/-- Every spanning tree contains a cut edge of every proper cut side, so the cut indicator
satisfies the spanning-tree covering inequality. -/
theorem treeEdgeSum_cutIndicator_ge_one_of_isProperCutSide
    {S : Finset V} (hS : SimpleGraph.IsProperCutSide S)
    {T : G.Subgraph} (hT : T.spanningCoe.IsTree) :
    1 ≤ treeEdgeSum G (cutIndicator G S) T := by
  classical
  rcases (SimpleGraph.isProperCutSide_iff (S := S)).1 hS with ⟨hSnonempty, hSproper⟩
  rcases hSnonempty with ⟨u, huS⟩
  have hnotAll : ¬ ∀ v : V, v ∈ S := by
    intro hAll
    apply hSproper
    ext v
    simp [hAll v]
  rcases not_forall.mp hnotAll with ⟨v, hvS⟩
  rcases hT.connected u v with ⟨p⟩
  obtain ⟨d, hdMem, hdIn, hdOut⟩ := p.exists_boundary_dart (S : Set V) huS hvS
  rcases d with ⟨⟨a, b⟩, hab⟩
  let e : G.edgeSet := ⟨s(a, b), by
    rw [SimpleGraph.mem_edgeSet]
    exact T.adj_sub (by simpa using hab)⟩
  have heCut : e ∈ cutEdges G S := by
    rw [mem_cutEdges_iff]
    exact ⟨a, hdIn, b, hdOut, rfl⟩
  have heT : e.1 ∈ T.edgeSet := by
    change s(a, b) ∈ T.edgeSet
    rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe T, SimpleGraph.mem_edgeSet]
    exact hab
  have hnonneg :
      ∀ e' : G.edgeSet, 0 ≤ if e'.1 ∈ T.edgeSet then cutIndicator G S e' else 0 := by
    intro e'
    by_cases he' : e'.1 ∈ T.edgeSet
    · by_cases heCut' : e' ∈ cutEdges G S
      · simp [cutIndicator_apply, he', heCut']
      · simp [cutIndicator_apply, he', heCut']
    · simp [he']
  calc
    1 = if e.1 ∈ T.edgeSet then cutIndicator G S e else 0 := by
      simp [cutIndicator_apply, heCut, heT]
    _ ≤ treeEdgeSum G (cutIndicator G S) T := by
      rw [treeEdgeSum_def]
      exact Finset.single_le_sum (fun e' _ ↦ hnonneg e') (by simp)

/-- A proper cut side yields a feasible `0`-`1` solution of the spanning-tree-cover
formulation. -/
theorem cutIndicator_feasible_of_isProperCutSide
    {S : Finset V} (hS : SimpleGraph.IsProperCutSide S) :
    feasible G (cutIndicator G S) := by
  refine (feasible_iff (G := G)).2 ?_
  refine ⟨?_, ?_⟩
  · intro T hT
    exact treeEdgeSum_cutIndicator_ge_one_of_isProperCutSide (G := G) hS hT
  · intro e
    by_cases he : e ∈ cutEdges G S
    · simp [cutIndicator_apply, he]
    · simp [cutIndicator_apply, he]

/-- The set of edges assigned value `1` by `x`. -/
@[expose] def positiveEdges (x : G.edgeSet → ℝ) : Set (Sym2 V) :=
  ((↑) '' {e : G.edgeSet | x e = 1})

/-- Delete the edges with coordinate `1` from the top subgraph. For a binary assignment,
the retained edges are exactly those with coordinate `0`. -/
@[expose] def zeroEdgeSubgraph (x : G.edgeSet → ℝ) : G.Subgraph :=
  (⊤ : G.Subgraph).deleteEdges (positiveEdges G x)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- An ambient graph edge belongs to `positiveEdges G x` exactly when its coordinate under `x`
is `1`. -/
theorem mem_positiveEdges_iff
    {x : G.edgeSet → ℝ} {e : G.edgeSet} :
    e.1 ∈ positiveEdges G x ↔ x e = 1 := by
  constructor
  · intro he
    rcases he with ⟨e', he', hEq⟩
    have : e' = e := Subtype.ext hEq
    simpa [this] using he'
  · intro he
    exact ⟨e, he, rfl⟩

omit [DecidableEq V] in
/-- For a feasible `0`-`1` point, the edges of `zeroEdgeSubgraph G x` are exactly the edges with
coordinate `0`. -/
theorem mem_zeroEdgeSubgraph_edgeSet_iff_of_feasible
    {x : G.edgeSet → ℝ} (hx : feasible G x) {e : G.edgeSet} :
    e.1 ∈ (zeroEdgeSubgraph G x).edgeSet ↔ x e = 0 := by
  rcases e with ⟨e, heG⟩
  revert heG
  refine Sym2.inductionOn e ?_
  intro u v heG
  have huv : G.Adj u v := by
    rw [← SimpleGraph.mem_edgeSet]
    exact heG
  let e' : G.edgeSet := ⟨s(u, v), by
    rw [SimpleGraph.mem_edgeSet]
    exact huv⟩
  have heq : e' = ⟨s(u, v), heG⟩ := by
    apply Subtype.ext
    rfl
  constructor
  · intro hmem
    have hnotPos : e'.1 ∉ positiveEdges G x := by
      rw [zeroEdgeSubgraph, Subgraph.mem_edgeSet, Subgraph.deleteEdges_adj,
        Subgraph.top_adj] at hmem
      exact hmem.2
    rcases feasible_binary (G := G) hx e' with hzero | hone
    · simpa [e', heq] using hzero
    · exfalso
      exact hnotPos ((mem_positiveEdges_iff (G := G) (x := x) (e := e')).2 hone)
  · intro hzero
    rw [zeroEdgeSubgraph, Subgraph.mem_edgeSet, Subgraph.deleteEdges_adj, Subgraph.top_adj]
    refine ⟨huv, ?_⟩
    intro hpos
    have hx1 : x e' = 1 := (mem_positiveEdges_iff (G := G) (x := x) (e := e')).1 hpos
    have hx0' : x e' = 0 := by simpa [e', heq] using hzero
    exact zero_ne_one (hx0'.symm.trans hx1)

omit [DecidableEq V] in
/-- A feasible `0`-`1` solution cannot leave a connected subgraph on the zero-valued edges,
because that subgraph would contain a spanning tree with tree sum `0`. -/
theorem zeroEdgeSubgraph_not_connected_of_feasible
    {x : G.edgeSet → ℝ} (hx : feasible G x) :
    ¬ (zeroEdgeSubgraph G x).spanningCoe.Connected := by
  intro hconn
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  let T' : G.Subgraph := SimpleGraph.toSubgraph T <|
    le_trans hTle <| by
      simpa [zeroEdgeSubgraph] using
        (SimpleGraph.Subgraph.spanningCoe_deleteEdges_le (⊤ : G.Subgraph) (positiveEdges G x))
  have hTcoe : T'.spanningCoe = T := by
    ext u v
    simp only [T', SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.toSubgraph_adj]
  have hTtree' : T'.spanningCoe.IsTree := hTcoe.symm ▸ hTtree
  have hTsub : T' ≤ zeroEdgeSubgraph G x := by
    constructor
    · simp [T', zeroEdgeSubgraph]
    · intro u v huv
      exact hTle huv
  have hsumZero : treeEdgeSum G x T' = 0 := by
    rw [treeEdgeSum_def]
    apply Finset.sum_eq_zero
    intro e _
    by_cases heT : e.1 ∈ T'.edgeSet
    · have heZeroSub : e.1 ∈ (zeroEdgeSubgraph G x).edgeSet :=
        SimpleGraph.Subgraph.edgeSet_mono hTsub heT
      have hx0 : x e = 0 :=
        (mem_zeroEdgeSubgraph_edgeSet_iff_of_feasible (G := G) hx).1 heZeroSub
      simp [heT, hx0]
    · simp [heT]
  have hge := feasible_tree_ge_one (G := G) hx hTtree'
  have : (1 : ℝ) ≤ 0 := by simpa [hsumZero] using hge
  exact (not_le_of_gt zero_lt_one) this

/-- Every feasible `0`-`1` point dominates the weight of some proper cut side. -/
theorem existsProperCutSide_le_objective_of_feasible
    (hG : G.Connected) (w : G.edgeSet → ℝ) (hw : ∀ e : G.edgeSet, 0 ≤ w e)
    {x : G.edgeSet → ℝ} (hx : feasible G x) :
    ∃ S : Finset V, SimpleGraph.IsProperCutSide S ∧ G.cutWeight w S ≤ objective G w x := by
  classical
  let H0 := zeroEdgeSubgraph G x
  have hnotConn : ¬ H0.spanningCoe.Connected :=
    zeroEdgeSubgraph_not_connected_of_feasible (G := G) hx
  obtain ⟨u, huReach⟩ := (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mp hG
  have hnotAll : ¬ ∀ v : V, H0.spanningCoe.Reachable u v := by
    intro huAll
    apply hnotConn
    exact (SimpleGraph.connected_iff_exists_forall_reachable (G := H0.spanningCoe)).2 ⟨u, huAll⟩
  obtain ⟨v, hvNotReach⟩ := not_forall.mp hnotAll
  let C := H0.spanningCoe.connectedComponentMk u
  let S : Finset V := C.supp.toFinset
  have huS : u ∈ S := by
    simp [S, C]
  have hvNotS : v ∉ S := by
    intro hvS
    apply hvNotReach
    have hvSet : v ∈ C.supp := by
      simpa [S] using hvS
    exact SimpleGraph.Reachable.symm <|
      by simpa [C] using
        (SimpleGraph.ConnectedComponent.mem_supp_iff
          (C := H0.spanningCoe.connectedComponentMk u)
          (v := v)).1 hvSet
  have hS : SimpleGraph.IsProperCutSide S := by
    refine (SimpleGraph.isProperCutSide_iff (S := S)).2 ?_
    refine ⟨⟨u, huS⟩, ?_⟩
    intro hEq
    exact hvNotS (by simp [hEq])
  have hcutOne : ∀ e ∈ cutEdges G S, x e = 1 := by
    intro e heCut
    rw [mem_cutEdges_iff] at heCut
    rcases heCut with ⟨u', hu'S, v', hv'S, hEq⟩
    have hu'Comp : u' ∈ C.supp := by
      simpa [S, C] using hu'S
    by_cases hx0 : x e = 0
    · have heZero : e.1 ∈ H0.edgeSet :=
        (mem_zeroEdgeSubgraph_edgeSet_iff_of_feasible (G := G) hx).2 hx0
      have hadjH0 : H0.spanningCoe.Adj u' v' := by
        have heZero' : e.1 ∈ H0.spanningCoe.edgeSet := by
          simpa [SimpleGraph.Subgraph.edgeSet_spanningCoe] using heZero
        have : s(u', v') ∈ H0.spanningCoe.edgeSet := by
          simpa [hEq] using heZero'
        rwa [SimpleGraph.mem_edgeSet] at this
      have hv'Comp : v' ∈ C.supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C hadjH0).mp hu'Comp
      have : v' ∈ S := by simpa [S, C] using hv'Comp
      exact False.elim (hv'S this)
    · rcases feasible_binary (G := G) hx e with hzero | hone
      · exact False.elim (hx0 hzero)
      · exact hone
  have hpointwise : ∀ e : G.edgeSet, cutIndicator G S e ≤ x e := by
    intro e
    by_cases heCut : e ∈ cutEdges G S
    · have hx1 := hcutOne e heCut
      simp [cutIndicator_apply, heCut, hx1]
    · rcases feasible_binary (G := G) hx e with hzero | hone
      · simp [cutIndicator_apply, heCut, hzero]
      · simp [cutIndicator_apply, heCut, hone]
  refine ⟨S, hS, ?_⟩
  calc
    G.cutWeight w S = objective G w (cutIndicator G S) := by
      symm
      exact objective_cutIndicator_eq_cutWeight (G := G) w S
    _ ≤ objective G w x := by
      rw [objective_def, objective_def]
      exact Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left (hpointwise e) (hw e)

/-- For a finite connected simple graph `G` with nonnegative real edge weights `w`, a value `r`
is the least attained weight of a proper cut if and only if it is the least attained objective
value of the `0`-`1` spanning-tree-cover formulation. -/
theorem isLeast_cutObjectiveValues_iff_isLeast_objectiveValues
    (w : G.edgeSet → ℝ) (hG : G.Connected) (hw : ∀ e : G.edgeSet, 0 ≤ w e) {r : ℝ} :
    IsLeast (cutObjectiveValues G w) r ↔ IsLeast (objectiveValues G w) r := by
  classical
  constructor
  · intro hr
    rcases hr with ⟨hrMem, hrMin⟩
    rcases (mem_cutObjectiveValues_iff G).1 hrMem with
      ⟨S, hS, hObj⟩
    refine ⟨?_, ?_⟩
    · -- A least cut value is attained by its cut indicator.
      refine (mem_objectiveValues_iff G).2 ?_
      refine ⟨cutIndicator G S, cutIndicator_feasible_of_isProperCutSide G hS, ?_⟩
      rw [objective_cutIndicator_eq_cutWeight]
      exact hObj
    · intro r' hr'
      rcases (mem_objectiveValues_iff G).1 hr' with ⟨x, hx, hxr⟩
      rcases existsProperCutSide_le_objective_of_feasible G hG w hw hx with ⟨S', hS', hle⟩
      have hrCut : G.cutWeight w S' ∈ cutObjectiveValues G w :=
        cutWeight_mem_cutObjectiveValues G w hS'
      calc
        r ≤ G.cutWeight w S' := hrMin hrCut
        _ ≤ objective G w x := hle
        _ = r' := hxr
  · intro hr
    rcases hr with ⟨hrMem, hrMin⟩
    rcases (mem_objectiveValues_iff G).1 hrMem with
      ⟨x, hx, hObj⟩
    rcases existsProperCutSide_le_objective_of_feasible G hG w hw hx with ⟨S, hS, hle⟩
    have hcutMem : G.cutWeight w S ∈ cutObjectiveValues G w :=
      cutWeight_mem_cutObjectiveValues G w hS
    refine ⟨?_, ?_⟩
    · -- The dominating cut must attain the same least value.
      have hObjMem : objective G w (cutIndicator G S) ∈ objectiveValues G w :=
        (mem_objectiveValues_iff G).2
          ⟨cutIndicator G S, cutIndicator_feasible_of_isProperCutSide G hS, rfl⟩
      have hUpper : r ≤ objective G w (cutIndicator G S) := hrMin hObjMem
      have hLower : G.cutWeight w S ≤ r := by
        calc
          G.cutWeight w S ≤ objective G w x := hle
          _ = r := hObj
      have hEq : G.cutWeight w S = r := by
        rw [objective_cutIndicator_eq_cutWeight G] at hUpper
        exact le_antisymm hLower hUpper
      exact (mem_cutObjectiveValues_iff G).2 ⟨S, hS, hEq⟩
    · intro r' hr'
      rcases (mem_cutObjectiveValues_iff G).1 hr' with ⟨S', hS', hS'r⟩
      have hrObj : objective G w (cutIndicator G S') ∈ objectiveValues G w :=
        (mem_objectiveValues_iff G).2
          ⟨cutIndicator G S', cutIndicator_feasible_of_isProperCutSide G hS', rfl⟩
      calc
        r ≤ objective G w (cutIndicator G S') := hrMin hrObj
        _ = G.cutWeight w S' := objective_cutIndicator_eq_cutWeight G w S'
        _ = r' := hS'r

end SimpleGraph.MinimumCut
