module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Real.Basic
public import ReasLib.Combinatorics.SimpleGraph.Cuts
public import ReasLib.Combinatorics.SimpleGraph.CutWeight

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
