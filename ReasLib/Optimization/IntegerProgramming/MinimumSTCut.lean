/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Basic.Real.Basic
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.CutWeight
public import ReasLib.Optimization.MinimumCut

/-!
# A binary path formulation of minimum s–t cut

A binary edge assignment is feasible when it selects at least one edge of
every path between the terminals. Cut indicators give feasible assignments.
Conversely, the vertices reachable from the source along zero-valued edges
form a cut side whose crossing edges are all selected. For a finite connected
undirected graph with distinct terminals and nonnegative edge weights, this
gives the same least objective value for the path formulation and for minimum
cut.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.
-/

open scoped BigOperators

public section

namespace SimpleGraph.MinimumSTCut

universe u

variable {V : Type u}

section CutObjectiveValues

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The real weights attained by finite `s,t`-cut sides in `G` under edge weights `w`. -/
def cutObjectiveValues (s t : V) (w : G.edgeSet → ℝ) : Set ℝ :=
  {r | ∃ S : Finset V, SimpleGraph.IsSTCutSide s t S ∧ G.cutWeight w S = r}

/-- Membership in `cutObjectiveValues G s t w` is witnessed by an `s,t`-cut side of weight `r`. -/
theorem mem_cutObjectiveValues_iff
    {s t : V} {w : G.edgeSet → ℝ} {r : ℝ} :
    r ∈ cutObjectiveValues G s t w ↔
      ∃ S : Finset V, SimpleGraph.IsSTCutSide s t S ∧ G.cutWeight w S = r := by
  rfl

/-- Every `s,t`-cut side contributes its cut weight to `cutObjectiveValues G s t w`. -/
theorem cutWeight_mem_cutObjectiveValues
    {s t : V} (w : G.edgeSet → ℝ) {S : Finset V} (hS : SimpleGraph.IsSTCutSide s t S) :
    G.cutWeight w S ∈ cutObjectiveValues G s t w := by
  rw [mem_cutObjectiveValues_iff]
  exact ⟨S, hS, rfl⟩

end CutObjectiveValues

section

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The sum of edge variables `x` over the edges occurring in a graph path `p`. -/
noncomputable def pathEdgeSum (x : G.edgeSet → ℝ) {s t : V} (p : G.Path s t) : ℝ :=
  open scoped Classical in
    ∑ e : G.edgeSet, if e.1 ∈ (p : G.Walk s t).edgeSet then x e else 0

/-- `pathEdgeSum G x p` expands to the ambient edge sum filtered by path-edge membership. -/
theorem pathEdgeSum_def
    (x : G.edgeSet → ℝ) {s t : V} (p : G.Path s t) :
    pathEdgeSum G x p =
      (open scoped Classical in
        ∑ e : G.edgeSet, if e.1 ∈ (p : G.Walk s t).edgeSet then x e else 0) := by
  rfl

/-- The feasible region of binary edge assignments covering every `s,t`-path with weight at least one. -/
def feasible (s t : V) (x : G.edgeSet → ℝ) : Prop :=
  (∀ p : G.Path s t, 1 ≤ pathEdgeSum G x p) ∧
    ∀ e : G.edgeSet, x e = 0 ∨ x e = 1

/-- Feasibility consists of the path-cover inequalities and binary edge coordinates. -/
theorem feasible_iff
    {s t : V} {x : G.edgeSet → ℝ} :
    feasible G s t x ↔
      (∀ p : G.Path s t, 1 ≤ pathEdgeSum G x p) ∧
        ∀ e : G.edgeSet, x e = 0 ∨ x e = 1 := by
  rfl

/-- A feasible assignment has path-edge sum at least one on every `s,t`-path. -/
theorem feasible_path_ge_one
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) (p : G.Path s t) :
    1 ≤ pathEdgeSum G x p := by
  rw [feasible_iff] at hx
  exact hx.1 p

/-- A feasible assignment is binary on every edge coordinate. -/
theorem feasible_binary
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) (e : G.edgeSet) :
    x e = 0 ∨ x e = 1 := by
  rw [feasible_iff] at hx
  exact hx.2 e

/-- The weighted edge objective of a binary `s,t`-path-cover assignment. -/
def objective (w : G.edgeSet → ℝ) (x : G.edgeSet → ℝ) : ℝ :=
  ∑ e : G.edgeSet, w e * x e

/-- `objective G w x` expands to the finite weighted sum of edge coordinates. -/
theorem objective_def
    (w : G.edgeSet → ℝ) (x : G.edgeSet → ℝ) :
    objective G w x = ∑ e : G.edgeSet, w e * x e := by
  rfl

/-- The real objective values attained by feasible binary `s,t`-path-cover assignments. -/
def objectiveValues (s t : V) (w : G.edgeSet → ℝ) : Set ℝ :=
  {r | ∃ x : G.edgeSet → ℝ, feasible G s t x ∧ objective G w x = r}

/-- Membership in `objectiveValues G s t w` is witnessed by a feasible assignment attaining `r`. -/
theorem mem_objectiveValues_iff
    {s t : V} {w : G.edgeSet → ℝ} {r : ℝ} :
    r ∈ objectiveValues G s t w ↔
      ∃ x : G.edgeSet → ℝ, feasible G s t x ∧ objective G w x = r := by
  rfl

end

section

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The cut indicator of an `s,t`-cut side meets every `s,t`-path in at least one edge, so its
`pathEdgeSum` is at least `1` on every `s,t`-path. -/
theorem pathEdgeSum_cutIndicator_ge_one_of_isSTCutSide
    {s t : V} {S : Finset V} (hS : SimpleGraph.IsSTCutSide s t S) {p : G.Path s t} :
    1 ≤ pathEdgeSum G (SimpleGraph.MinimumCut.cutIndicator G S) p := by
  classical
  -- A path from inside the cut to outside it contains a boundary dart.
  rcases (SimpleGraph.isSTCutSide_iff (S := S)).1 hS with ⟨hsS, htS⟩
  obtain ⟨d, hdMem, hdIn, hdOut⟩ :=
    (p : G.Walk s t).exists_boundary_dart (S : Set V) hsS htS
  rcases d with ⟨⟨a, b⟩, hab⟩
  have heG : s(a, b) ∈ G.edgeSet := by
    rw [SimpleGraph.mem_edgeSet]
    exact hab
  let e : G.edgeSet := ⟨s(a, b), heG⟩
  have heSymm : e.1 = s(a, b) := rfl
  have heCut : e ∈ SimpleGraph.MinimumCut.cutEdges G S := by
    rw [SimpleGraph.MinimumCut.mem_cutEdges_iff]
    exact ⟨a, hdIn, b, hdOut, heSymm⟩
  have hePath : e.1 ∈ (p : G.Walk s t).edgeSet := by
    change s(a, b) ∈ (p : G.Walk s t).edges
    rw [SimpleGraph.Walk.edges]
    have hdEdge : (⟨⟨a, b⟩, hab⟩ : G.Dart).edge = s(a, b) := rfl
    exact List.mem_map.mpr ⟨⟨⟨a, b⟩, hab⟩, hdMem, hdEdge⟩
  have hnonneg :
      ∀ e2 : G.edgeSet,
        0 ≤ if e2.1 ∈ (p : G.Walk s t).edgeSet then
          SimpleGraph.MinimumCut.cutIndicator G S e2 else 0 := by
    intro e2
    by_cases he2 : e2.1 ∈ (p : G.Walk s t).edgeSet
    · by_cases heCut2 : e2 ∈ SimpleGraph.MinimumCut.cutEdges G S
      · simp [SimpleGraph.MinimumCut.cutIndicator_apply, he2, heCut2]
      · simp [SimpleGraph.MinimumCut.cutIndicator_apply, he2, heCut2]
    · simp [he2]
  -- The selected boundary edge contributes one, and all remaining summands are nonnegative.
  calc
    1 = if e.1 ∈ (p : G.Walk s t).edgeSet then
        SimpleGraph.MinimumCut.cutIndicator G S e else 0 := by
      simp [SimpleGraph.MinimumCut.cutIndicator_apply, heCut, hePath]
    _ ≤ pathEdgeSum G (SimpleGraph.MinimumCut.cutIndicator G S) p := by
      rw [pathEdgeSum_def]
      have heUniv : e ∈ (Finset.univ : Finset G.edgeSet) := Finset.mem_univ e
      exact Finset.single_le_sum (fun e2 _ ↦ hnonneg e2) heUniv

/-- Every `s,t`-cut side yields a feasible binary edge assignment through its cut indicator. -/
theorem cutIndicator_feasible_of_isSTCutSide
    {s t : V} {S : Finset V} (hS : SimpleGraph.IsSTCutSide s t S) :
    feasible G s t (SimpleGraph.MinimumCut.cutIndicator G S) := by
  -- The boundary-edge estimate supplies every path constraint.
  refine (feasible_iff (G := G)).2 ⟨?_, ?_⟩
  · intro p
    exact pathEdgeSum_cutIndicator_ge_one_of_isSTCutSide (G := G) hS
  · intro e
    -- The cut indicator is binary by its defining membership split.
    classical
    by_cases he : e ∈ SimpleGraph.MinimumCut.cutEdges G S
    · simp [SimpleGraph.MinimumCut.cutIndicator_apply, he]
    · simp [SimpleGraph.MinimumCut.cutIndicator_apply, he]

omit [DecidableEq V] in
/-- A binary assignment covering every `s,t`-path with sum at least one also covers every
spanning tree with sum at least one. -/
lemma minimumCutFeasible_of_feasible
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) :
    SimpleGraph.MinimumCut.feasible G x := by
  refine (SimpleGraph.MinimumCut.feasible_iff (G := G)).2 ⟨?_, ?_⟩
  · intro T hT
    -- A spanning tree contains an `s,t`-path, which is lifted to `G`.
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath s t
    have hle : T.spanningCoe ≤ G := SimpleGraph.Subgraph.spanningCoe_le T
    have hMappedPath : (p.mapLe hle).IsPath := hp.mapLe hle
    let q : G.Path s t := ⟨p.mapLe hle, hMappedPath⟩
    have hxNonneg : ∀ e : G.edgeSet, 0 ≤ x e := by
      intro e
      rcases feasible_binary (G := G) hx e with hzero | hone
      · simp [hzero]
      · simp [hone]
    have hpathEdgeInTree :
        ∀ e : G.edgeSet, e.1 ∈ (q : G.Walk s t).edgeSet → e.1 ∈ T.edgeSet := by
      intro e hePath
      have hePathT : e.1 ∈ p.edgeSet := by
        simpa [q, SimpleGraph.Walk.edgeSet_mapLe_eq_edgeSet] using hePath
      have heSpanning : e.1 ∈ T.spanningCoe.edgeSet :=
        p.edges_subset_edgeSet hePathT
      simpa [SimpleGraph.Subgraph.edgeSet_spanningCoe] using heSpanning
    -- Nonnegativity lets the tree sum dominate the sum over its selected path.
    calc
      1 ≤ pathEdgeSum G x q := feasible_path_ge_one (G := G) hx q
      _ ≤ SimpleGraph.MinimumCut.treeEdgeSum G x T := by
        rw [pathEdgeSum_def, SimpleGraph.MinimumCut.treeEdgeSum_def]
        apply Finset.sum_le_sum
        intro e _
        by_cases hePath : e.1 ∈ (q : G.Walk s t).edgeSet
        · have heTree := hpathEdgeInTree e hePath
          simp [hePath, heTree]
        · by_cases heTree : e.1 ∈ T.edgeSet
          · simp [hePath, heTree, hxNonneg e]
          · simp [hePath, heTree]
  · intro e
    exact feasible_binary (G := G) hx e

omit [DecidableEq V] in
/-- For a feasible `s,t` path-cover assignment, an ambient edge belongs to the zero-edge
subgraph exactly when its coordinate is zero. -/
lemma mem_zeroEdgeSubgraph_edgeSet_iff_of_feasible
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) {e : G.edgeSet} :
    e.1 ∈ (SimpleGraph.MinimumCut.zeroEdgeSubgraph G x).edgeSet ↔ x e = 0 := by
  -- Reuse the owner module zero-edge interface after transporting feasibility.
  exact SimpleGraph.MinimumCut.mem_zeroEdgeSubgraph_edgeSet_iff_of_feasible
    (G := G) (minimumCutFeasible_of_feasible (G := G) hx)

omit [DecidableEq V] in
/-- The spanning subgraph of zero-valued edges of a feasible path cover has no walk from
`s` to `t`. -/
lemma zeroEdgeSubgraph_not_reachable_of_feasible
    {s t : V} {x : G.edgeSet → ℝ} (hx : feasible G s t x) :
    ¬ (SimpleGraph.MinimumCut.zeroEdgeSubgraph G x).spanningCoe.Reachable s t := by
  intro hreach
  let H0 := SimpleGraph.MinimumCut.zeroEdgeSubgraph G x
  -- Replace a hypothetical zero-edge walk by a path, then lift it to the ambient graph.
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hle : H0.spanningCoe ≤ G := SimpleGraph.Subgraph.spanningCoe_le H0
  have hMappedPath : (p.mapLe hle).IsPath := hp.mapLe hle
  let q : G.Path s t := ⟨p.mapLe hle, hMappedPath⟩
  have hsumZero : pathEdgeSum G x q = 0 := by
    rw [pathEdgeSum_def]
    apply Finset.sum_eq_zero
    intro e _
    by_cases hePath : e.1 ∈ (q : G.Walk s t).edgeSet
    · have hePathH0 : e.1 ∈ p.edgeSet := by
        simpa [q, SimpleGraph.Walk.edgeSet_mapLe_eq_edgeSet] using hePath
      have heSpanning : e.1 ∈ H0.spanningCoe.edgeSet :=
        p.edges_subset_edgeSet hePathH0
      have heZero : e.1 ∈ H0.edgeSet := by
        simpa [SimpleGraph.Subgraph.edgeSet_spanningCoe] using heSpanning
      have hx0 : x e = 0 :=
        (mem_zeroEdgeSubgraph_edgeSet_iff_of_feasible (G := G) hx).1 heZero
      simp [hePath, hx0]
    · simp [hePath]
  -- Feasibility requires the lifted path sum to be at least one, contradicting its zero sum.
  have hge : 1 ≤ pathEdgeSum G x q := feasible_path_ge_one (G := G) hx q
  have honeLeZero : (1 : ℝ) ≤ 0 := by
    simpa [hsumZero] using hge
  exact (not_le_of_gt zero_lt_one) honeLeZero

/-- In a connected graph with distinct terminals and nonnegative edge weights, every feasible
binary path-cover assignment has objective at least the weight of some `s,t`-cut side. -/
theorem existsSTCutSide_le_objective_of_feasible
    {s t : V} (hG : G.Connected) (hst : s ≠ t) (w : G.edgeSet → ℝ)
    (hw : ∀ e : G.edgeSet, 0 ≤ w e) {x : G.edgeSet → ℝ} (hx : feasible G s t x) :
    ∃ S : Finset V, SimpleGraph.IsSTCutSide s t S ∧ G.cutWeight w S ≤ objective G w x := by
  classical
  let H0 := SimpleGraph.MinimumCut.zeroEdgeSubgraph G x
  let C := H0.spanningCoe.connectedComponentMk s
  let S : Finset V := C.supp.toFinset
  -- The component of `s` contains `s` and excludes `t` by zero-edge non-reachability.
  have hsS : s ∈ S := by
    simp [S, C]
  have htNotS : t ∉ S := by
    intro htS
    by_cases hsEqT : s = t
    · exact (hst hsEqT).elim
    · by_cases hstReach : G.Reachable s t
      · apply zeroEdgeSubgraph_not_reachable_of_feasible (G := G) hx
        have htComp : t ∈ C.supp := by
          simpa [S] using htS
        have htsReach : H0.spanningCoe.Reachable t s := by
          simpa [C, H0] using
            (SimpleGraph.ConnectedComponent.mem_supp_iff
              (C := H0.spanningCoe.connectedComponentMk s) (v := t)).1 htComp
        exact SimpleGraph.Reachable.symm htsReach
      · exact (hstReach (hG s t)).elim
  have hS : SimpleGraph.IsSTCutSide s t S := by
    exact (SimpleGraph.isSTCutSide_iff (S := S)).2 ⟨hsS, htNotS⟩
  -- Any edge leaving the zero-edge component must have coordinate one.
  have hcutOne :
      ∀ e ∈ SimpleGraph.MinimumCut.cutEdges G S, x e = 1 := by
    intro e heCut
    rw [SimpleGraph.MinimumCut.mem_cutEdges_iff] at heCut
    rcases heCut with ⟨u, huS, v, hvS, hEq⟩
    have huComp : u ∈ C.supp := by
      simpa [S, C] using huS
    by_cases hx0 : x e = 0
    · have heZero : e.1 ∈ H0.edgeSet :=
        (mem_zeroEdgeSubgraph_edgeSet_iff_of_feasible (G := G) hx).2 hx0
      have hadjH0 : H0.spanningCoe.Adj u v := by
        have heZero2 : e.1 ∈ H0.spanningCoe.edgeSet := by
          simpa [SimpleGraph.Subgraph.edgeSet_spanningCoe] using heZero
        have huvEdge : s(u, v) ∈ H0.spanningCoe.edgeSet := by
          simpa [hEq] using heZero2
        rwa [SimpleGraph.mem_edgeSet] at huvEdge
      have hvComp : v ∈ C.supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C hadjH0).mp huComp
      have hvS2 : v ∈ S := by
        simpa [S, C] using hvComp
      exact False.elim (hvS hvS2)
    · rcases feasible_binary (G := G) hx e with hzero | hone
      · exact False.elim (hx0 hzero)
      · exact hone
  have hpointwise :
      ∀ e : G.edgeSet, SimpleGraph.MinimumCut.cutIndicator G S e ≤ x e := by
    intro e
    by_cases heCut : e ∈ SimpleGraph.MinimumCut.cutEdges G S
    · have hx1 := hcutOne e heCut
      simp [SimpleGraph.MinimumCut.cutIndicator_apply, heCut, hx1]
    · rcases feasible_binary (G := G) hx e with hzero | hone
      · simp [SimpleGraph.MinimumCut.cutIndicator_apply, heCut, hzero]
      · simp [SimpleGraph.MinimumCut.cutIndicator_apply, heCut, hone]
  refine ⟨S, hS, ?_⟩
  -- Pointwise domination becomes the required weighted objective comparison.
  calc
    G.cutWeight w S = SimpleGraph.MinimumCut.objective G w
        (SimpleGraph.MinimumCut.cutIndicator G S) := by
      symm
      exact SimpleGraph.MinimumCut.objective_cutIndicator_eq_cutWeight (G := G) w S
    _ = ∑ e : G.edgeSet, w e * SimpleGraph.MinimumCut.cutIndicator G S e := by
      rw [SimpleGraph.MinimumCut.objective_def]
    _ ≤ ∑ e : G.edgeSet, w e * x e := by
      exact Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_left (hpointwise e) (hw e)
    _ = objective G w x := by
      rw [objective_def]

/-- For any finite vertex side `S`, its cut indicator has weighted path-cover objective equal
to the cut weight of `S`. -/
private theorem objective_cutIndicator_eq_cutWeight
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (S : Finset V) :
    objective G w (SimpleGraph.MinimumCut.cutIndicator G S) = G.cutWeight w S := by
  -- Both formulations use the same weighted edge sum, so the minimum-cut computation applies.
  simpa only [objective_def, SimpleGraph.MinimumCut.objective_def] using
    SimpleGraph.MinimumCut.objective_cutIndicator_eq_cutWeight G w S

/-- The indicator of an `s,t`-cut side attains a feasible binary `s,t`-path-cover objective
value. -/
private theorem objective_cutIndicator_mem_objectiveValues
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (w : G.edgeSet → ℝ) {S : Finset V} (hS : SimpleGraph.IsSTCutSide s t S) :
    objective G w (SimpleGraph.MinimumCut.cutIndicator G S) ∈ objectiveValues G s t w := by
  -- Feasibility of the indicator supplies the witness for attained objective membership.
  refine (mem_objectiveValues_iff G).2 ?_
  refine ⟨SimpleGraph.MinimumCut.cutIndicator G S, ?_, ?_⟩
  · exact cutIndicator_feasible_of_isSTCutSide G hS
  · rfl

/-- For a finite connected undirected graph `G` with distinct vertices `s` and
`t` and nonnegative edge weights `w`, the least attained `s,t`-cut value is exactly the least
attained value of the equivalent binary `s,t`-path-cover formulation
`SimpleGraph.MinimumSTCut.objectiveValues G s t w`. -/
theorem isLeast_cutObjectiveValues_iff_isLeast_objectiveValues
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (w : G.edgeSet → ℝ) (hG : G.Connected) (hst : s ≠ t)
    (hw : ∀ e : G.edgeSet, 0 ≤ w e) {r : ℝ} :
    IsLeast (cutObjectiveValues G s t w) r ↔ IsLeast (objectiveValues G s t w) r := by
  classical
  constructor
  · intro hr
    rcases hr with ⟨hrMem, hrMin⟩
    rcases (mem_cutObjectiveValues_iff G).1 hrMem with ⟨S, hS, hObj⟩
    refine ⟨?_, ?_⟩
    · -- The indicator of an attaining cut realizes the same path-cover objective value.
      refine (mem_objectiveValues_iff G).2 ?_
      refine ⟨SimpleGraph.MinimumCut.cutIndicator G S, ?_, ?_⟩
      · exact cutIndicator_feasible_of_isSTCutSide G hS
      · rw [objective_cutIndicator_eq_cutWeight G]
        exact hObj
    · -- Every feasible value dominates a cut value, hence also the least cut value.
      intro r' hr'
      rcases (mem_objectiveValues_iff G).1 hr' with ⟨x, hx, hxr⟩
      rcases existsSTCutSide_le_objective_of_feasible G hG hst w hw hx with
        ⟨S', hS', hle⟩
      have hrCut : G.cutWeight w S' ∈ cutObjectiveValues G s t w :=
        cutWeight_mem_cutObjectiveValues G w hS'
      calc
        r ≤ G.cutWeight w S' := hrMin hrCut
        _ ≤ objective G w x := hle
        _ = r' := hxr
  · intro hr
    rcases hr with ⟨hrMem, hrMin⟩
    rcases (mem_objectiveValues_iff G).1 hrMem with ⟨x, hx, hObj⟩
    rcases existsSTCutSide_le_objective_of_feasible G hG hst w hw hx with ⟨S, hS, hle⟩
    refine ⟨?_, ?_⟩
    · -- A dominated cut indicator and leastness force equality with the attained optimum.
      have hIndicatorMem :
          objective G w (SimpleGraph.MinimumCut.cutIndicator G S) ∈
            objectiveValues G s t w :=
        objective_cutIndicator_mem_objectiveValues G w hS
      have hUpper :
          r ≤ objective G w (SimpleGraph.MinimumCut.cutIndicator G S) := hrMin hIndicatorMem
      have hLower : G.cutWeight w S ≤ r := hle.trans_eq hObj
      rw [objective_cutIndicator_eq_cutWeight G] at hUpper
      have hEq : G.cutWeight w S = r := le_antisymm hLower hUpper
      refine (mem_cutObjectiveValues_iff G).2 ?_
      refine ⟨S, ?_, ?_⟩
      · exact hS
      · exact hEq
    · -- Each cut value is realized by its feasible indicator, so objective leastness applies.
      intro r' hr'
      rcases (mem_cutObjectiveValues_iff G).1 hr' with ⟨S', hS', hS'r⟩
      have hrObj :
          objective G w (SimpleGraph.MinimumCut.cutIndicator G S') ∈
            objectiveValues G s t w :=
        objective_cutIndicator_mem_objectiveValues G w hS'
      calc
        r ≤ objective G w (SimpleGraph.MinimumCut.cutIndicator G S') := hrMin hrObj
        _ = G.cutWeight w S' := objective_cutIndicator_eq_cutWeight G w S'
        _ = r' := hS'r


end

end SimpleGraph.MinimumSTCut

end
