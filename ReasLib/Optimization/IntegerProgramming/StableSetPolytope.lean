module

public import ReasLib.Optimization.Constraints.ValidInequality
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Pi

open scoped BigOperators

@[expose] public section

section StableSetPolytope

variable {V : Type}
variable (G : SimpleGraph V)

/-- The characteristic vector of a finite stable set, viewed in `ℝ^V`. -/
noncomputable def stableSetIndicator (s : Finset V) : V → ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  fun v ↦ if v ∈ s then 1 else 0

/-- On the support of `s`, `stableSetIndicator s` is `1`. -/
theorem stableSetIndicator_of_mem {s : Finset V} {v : V} (hv : v ∈ s) :
    stableSetIndicator s v = 1 := by
  classical
  simp [stableSetIndicator, hv]

/-- Away from the support of `s`, `stableSetIndicator s` is `0`. -/
theorem stableSetIndicator_of_notMem {s : Finset V} {v : V} (hv : v ∉ s) :
    stableSetIndicator s v = 0 := by
  classical
  simp [stableSetIndicator, hv]

/-- The stable-set vertices are the characteristic vectors of the stable sets of `G`. -/
noncomputable def stableSetVertices : Set (V → ℝ) :=
  {x | ∃ s : Finset V, G.IsIndepSet s ∧ x = stableSetIndicator s}

/-- A point is a stable-set vertex exactly when it is the characteristic vector of a stable set. -/
theorem mem_stableSetVertices_iff {x : V → ℝ} :
    x ∈ stableSetVertices G ↔ ∃ s : Finset V, G.IsIndepSet s ∧ x = stableSetIndicator s :=
  Iff.rfl

/-- The stable set polytope of `G` is the convex hull of its stable-set vertices. -/
noncomputable def stableSetPolytope : Set (V → ℝ) :=
  convexHull ℝ (stableSetVertices G)

/-- The stable set polytope is defined as the convex hull of `stableSetVertices G`. -/
theorem stableSetPolytope_eq_convexHull :
    stableSetPolytope G = convexHull ℝ (stableSetVertices G) :=
  rfl

/-- Every stable-set indicator belongs to the stable-set polytope. -/
theorem stableSetIndicator_mem_stableSetPolytope {s : Finset V} (hs : G.IsIndepSet s) :
    stableSetIndicator s ∈ stableSetPolytope G := by
  rw [stableSetPolytope_eq_convexHull]
  apply subset_convexHull
  rw [mem_stableSetVertices_iff]
  exact ⟨s, hs, rfl⟩

section CliqueInequalities

private def cliqueLinearMap (K : Finset V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ v ∈ K, LinearMap.proj v

private lemma clique_sum_stableSetIndicator_le_one
    {K s : Finset V} (hK : G.IsClique K) (hs : G.IsIndepSet s) :
    K.sum (fun v ↦ stableSetIndicator s v) ≤ 1 := by
  classical
  have hsum :
      K.sum (fun v ↦ stableSetIndicator s v) = ((K.filter fun v ↦ v ∈ s).card : ℝ) := by
    have hfilter : K.filter (fun v ↦ v ∈ s) = K ∩ s := by
      ext v
      simp
    rw [hfilter]
    simp [stableSetIndicator]
  have hcard : (K.filter fun v ↦ v ∈ s).card ≤ 1 := by
    refine Finset.card_le_one_iff.2 ?_
    intro a b ha hb
    by_contra hab
    have haK : a ∈ K := (Finset.mem_filter.mp ha).1
    have hbK : b ∈ K := (Finset.mem_filter.mp hb).1
    have has : a ∈ s := (Finset.mem_filter.mp ha).2
    have hbs : b ∈ s := (Finset.mem_filter.mp hb).2
    exact (hs has hbs hab) (hK haK hbK hab)
  rw [hsum]
  exact_mod_cast hcard

private lemma clique_sum_le_one_of_mem_stableSetPolytope
    (K : Finset V) (hK : G.IsClique K) (x : V → ℝ) (hx : x ∈ stableSetPolytope G) :
    K.sum x ≤ 1 := by
  let H : Set (V → ℝ) := {y : V → ℝ | K.sum (fun v ↦ y v) ≤ 1}
  have hconvex : Convex ℝ H := by
    simpa [H, cliqueLinearMap, LinearMap.proj_apply] using
      convex_halfSpace_le (cliqueLinearMap K).isLinear (1 : ℝ)
  have hsubset : convexHull ℝ (stableSetVertices G) ⊆ H := by
    refine convexHull_min ?_ hconvex
    intro y hy
    rw [mem_stableSetVertices_iff] at hy
    rcases hy with ⟨s, hs, rfl⟩
    exact clique_sum_stableSetIndicator_le_one G hK hs
  rw [stableSetPolytope_eq_convexHull] at hx
  exact hsubset hx

/-- If `K` is a clique of `G`, then the inequality `∑ j ∈ K, x j ≤ 1` is valid for the stable-set polytope. -/
theorem clique_sum_le_one_on_stableSetPolytope [Finite V]
    (K : Finset V) (hK : G.IsClique K) (x : V → ℝ) (hx : x ∈ stableSetPolytope G) :
    K.sum x ≤ 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact clique_sum_le_one_of_mem_stableSetPolytope G K hK x hx

end CliqueInequalities

end StableSetPolytope


section StableSetPolytopeExtra

variable {V : Type}
variable (G : SimpleGraph V)

/-- For a clique `K`, its indicator vector defines a valid inequality on the stable-set polytope. -/
theorem clique_indicator_valid_inequality_on_stableSetPolytope
    [Fintype V] {K : Finset V} (hK : G.IsClique K) :
    is_valid_inequality (stableSetPolytope G) (stableSetIndicator K) 1 := by
  rw [is_valid_inequality_iff]
  intro x hx
  simpa [dotProduct, stableSetIndicator, Finset.sum_ite_mem] using
    clique_sum_le_one_on_stableSetPolytope G K hK x hx

/-- Distinct nonadjacent vertices form an independent two-element finite set. -/
lemma isIndepSet_pair_of_not_adj [DecidableEq V] {u v : V} (huv : u ≠ v)
    (hNotAdj : ¬ G.Adj u v) :
    G.IsIndepSet ({u, v} : Finset V) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro a ha b hb hab
  have ha' : a = u ∨ a = v := by simpa using ha
  have hb' : b = u ∨ b = v := by simpa using hb
  rcases ha' with rfl | rfl
  · rcases hb' with rfl | rfl
    · exact (hab rfl).elim
    · simpa [SimpleGraph.adj_comm] using hNotAdj
  · rcases hb' with rfl | rfl
    · simpa [SimpleGraph.adj_comm] using hNotAdj
    · exact (hab rfl).elim

/-- The indicator of a distinct nonadjacent pair belongs to the stable-set polytope. -/
theorem pairIndicator_mem_stableSetPolytope_of_not_adj [DecidableEq V] {u v : V} (huv : u ≠ v)
    (hNotAdj : ¬ G.Adj u v) :
    stableSetIndicator ({u, v} : Finset V) ∈ stableSetPolytope G := by
  exact stableSetIndicator_mem_stableSetPolytope G <| isIndepSet_pair_of_not_adj G huv hNotAdj

/-- If a finite set contains two distinct vertices, the pair indicator sums to at least two. -/
lemma two_le_sum_stableSetIndicator_pair_of_mem [DecidableEq V] {Q : Finset V} {u v : V}
    (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) :
    (2 : ℝ) ≤ Q.sum (stableSetIndicator ({u, v} : Finset V)) := by
  have hsubset : ({u, v} : Finset V) ⊆ Q := by
    intro w hw
    have hw' : w = u ∨ w = v := by simpa using hw
    rcases hw' with rfl | rfl <;> assumption
  have hpairSum :
      ({u, v} : Finset V).sum (stableSetIndicator ({u, v} : Finset V)) =
        ({u, v} : Finset V).sum (fun _ ↦ (1 : ℝ)) := by
    refine Finset.sum_congr rfl ?_
    intro w hw
    simpa using stableSetIndicator_of_mem hw
  calc
    (2 : ℝ) = ({u, v} : Finset V).sum (fun _ ↦ (1 : ℝ)) := by simp [huv]
    _ = ({u, v} : Finset V).sum (stableSetIndicator ({u, v} : Finset V)) := hpairSum.symm
    _ ≤ Q.sum (stableSetIndicator ({u, v} : Finset V)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
      intro w hwQ hwPair
      by_cases hmem : w ∈ ({u, v} : Finset V)
      · exact False.elim (hwPair hmem)
      · have hne : ¬ (w = u ∨ w = v) := by simpa using hmem
        simp [stableSetIndicator, hne]

/-- Validity of all clique inequalities forces the indexing set to be a clique. -/
theorem isClique_of_clique_inequality_valid_on_stableSetPolytope
    {Q : Finset V}
    (hQ : ∀ ⦃x : V → ℝ⦄, x ∈ stableSetPolytope G → Q.sum x ≤ 1) :
    G.IsClique Q := by
  classical
  by_contra hNotClique
  rw [SimpleGraph.not_isClique_iff] at hNotClique
  rcases hNotClique with ⟨u, v, huv, hNotAdj⟩
  have huv_val : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have hPairMem : stableSetIndicator ({u.1, v.1} : Finset V) ∈ stableSetPolytope G :=
    pairIndicator_mem_stableSetPolytope_of_not_adj G huv_val (by simpa using hNotAdj)
  have hTwoLe : (2 : ℝ) ≤ Q.sum (stableSetIndicator ({u.1, v.1} : Finset V)) :=
    two_le_sum_stableSetIndicator_pair_of_mem u.2 v.2 huv_val
  have hOneGe : Q.sum (stableSetIndicator ({u.1, v.1} : Finset V)) ≤ 1 := hQ hPairMem
  exact (not_le_of_gt (show (2 : ℝ) > 1 from one_lt_two)) (le_trans hTwoLe hOneGe)

/-- A finite set is a clique exactly when its sum inequality holds throughout the stable-set polytope. -/
theorem isClique_iff_clique_sum_le_one_on_stableSetPolytope [Finite V] {K : Finset V} :
    G.IsClique K ↔ ∀ ⦃x : V → ℝ⦄, x ∈ stableSetPolytope G → K.sum x ≤ 1 := by
  constructor
  · intro hK x hx
    exact clique_sum_le_one_on_stableSetPolytope G K hK x hx
  · exact isClique_of_clique_inequality_valid_on_stableSetPolytope G

/-- A finite set is a clique exactly when its indicator gives a valid inequality. -/
theorem isClique_iff_clique_indicator_valid_inequality_on_stableSetPolytope
    [Fintype V] {K : Finset V} :
    G.IsClique K ↔ is_valid_inequality (stableSetPolytope G) (stableSetIndicator K) 1 := by
  rw [is_valid_inequality_iff]
  simpa [dotProduct, stableSetIndicator, Finset.sum_ite_mem] using
    (isClique_iff_clique_sum_le_one_on_stableSetPolytope G :
      G.IsClique K ↔ ∀ ⦃x : V → ℝ⦄, x ∈ stableSetPolytope G → K.sum x ≤ 1)

end StableSetPolytopeExtra
