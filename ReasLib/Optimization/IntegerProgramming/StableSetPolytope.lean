/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ValidInequality
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis

/-!
# The stable-set polytope

The stable-set polytope of a graph is the convex hull of the indicator vectors
of its finite independent sets. For a finite graph it is full-dimensional, since
it contains the origin and every coordinate vector. The inequality bounding
the sum on a vertex set by one is valid exactly when the set is a clique.
The sum over all vertices is bounded by the graph's independence number.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.
-/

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

/-- Dotting `stableSetIndicator S` with `x` recovers the coordinate sum over `S`. -/
theorem stableSetIndicator_dotProduct [Fintype V]
    (S : Finset V) (x : V → ℝ) :
    stableSetIndicator S ⬝ᵥ x = S.sum x := by
  classical
  simp [dotProduct, stableSetIndicator, Finset.sum_ite_mem]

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

section

variable {V : Type} (G : SimpleGraph V)

/-- The empty stable set has zero indicator vector. -/
lemma stableSetIndicator_empty :
    stableSetIndicator (∅ : Finset V) = 0 := by
  ext v
  exact stableSetIndicator_of_notMem (Finset.notMem_empty v)

/-- Singleton stable sets give coordinate unit vectors. -/
lemma stableSetIndicator_singleton [DecidableEq V] (v : V) :
    stableSetIndicator ({v} : Finset V) = Pi.single v 1 := by
  ext u
  by_cases huv : u = v
  · subst u
    simpa using stableSetIndicator_of_mem (s := {v}) (Finset.mem_singleton_self v)
  · rw [stableSetIndicator_of_notMem (s := {v}) (by simpa using huv)]
    simp [huv]

/-- Two-point indicators split as a sum of coordinate unit vectors. -/
lemma stableSetIndicator_pair_of_ne [DecidableEq V] {v w : V} (hvw : v ≠ w) :
    stableSetIndicator ({v, w} : Finset V) = Pi.single v 1 + Pi.single w 1 := by
  ext u
  by_cases huv : u = v
  · subst u
    rw [stableSetIndicator_of_mem (s := {v, w}) (Finset.mem_insert_self _ _)]
    simp [hvw]
  · by_cases huw : u = w
    · subst u
      rw [stableSetIndicator_of_mem (s := {v, w}) (by simp)]
      simp [huv]
    · rw [stableSetIndicator_of_notMem (s := {v, w}) (by simp [huv, huw])]
      simp [huv, huw]

open scoped Classical in
/-- Singleton coordinate points belong to the stable-set polytope. -/
lemma single_mem_stableSetPolytope (v : V) :
    (Pi.single v (1 : ℝ) : V → ℝ) ∈ stableSetPolytope G := by
  classical
  -- Rewrite the singleton indicator into the corresponding sparse coordinate vector.
  simpa [stableSetIndicator_singleton] using
    (stableSetIndicator_mem_stableSetPolytope G
      (by simp : G.IsIndepSet ({v} : Finset V)))

open scoped Classical in
/-- Stable pairs give sparse two-coordinate points of the stable-set
polytope. -/
lemma add_single_mem_stableSetPolytope_of_isIndepSet_pair {u v : V} (huv : u ≠ v)
    (huv_indep : G.IsIndepSet ({u, v} : Finset V)) :
    (Pi.single u (1 : ℝ) + Pi.single v 1 : V → ℝ) ∈ stableSetPolytope G := by
  classical
  simpa [stableSetIndicator_pair_of_ne huv] using
    (stableSetIndicator_mem_stableSetPolytope G huv_indep)

open scoped Classical in
/-- `0` together with the coordinate unit vectors is affinely
independent in `ℝ^V`. -/
private lemma affineIndependentNoneOrSingle :
    AffineIndependent ℝ
      (fun o : Option V ↦ Option.elim o (0 : V → ℝ) (fun v ↦ Pi.single v (1 : ℝ))) := by
  classical
  let p : Option V → V → ℝ :=
    fun o ↦ Option.elim o (0 : V → ℝ) (fun v ↦ Pi.single v (1 : ℝ))
  let e : {o : Option V // o ≠ none} → V := fun o ↦
    match o with
    | ⟨none, hnone⟩ => False.elim (hnone rfl)
    | ⟨some v, _⟩ => v
  have he_injective : Function.Injective e := by
    intro a b hab
    rcases a with ⟨oa, hoa⟩
    rcases b with ⟨ob, hob⟩
    cases oa with
    | none => exact False.elim (hoa rfl)
    | some va =>
        cases ob with
        | none => exact False.elim (hob rfl)
        | some vb =>
            simp only [ne_eq] at hab
            subst hab
            rfl
  -- Affine independence reduces to linear independence of the standard basis.
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p none]
  have hvsub :
      (fun i : {o : Option V // o ≠ none} ↦ (p i -ᵥ p none : V → ℝ)) =
        fun i : {o : Option V // o ≠ none} ↦ Pi.single (e i) (1 : ℝ) := by
    funext i
    rcases i with ⟨o, ho⟩
    cases o with
    | none => exact False.elim (ho rfl)
    | some v =>
        simp [p, e, vsub_eq_sub]
  rw [hvsub]
  exact (Pi.linearIndependent_single_one V ℝ).comp e he_injective

/-- The stable-set polytope spans the whole ambient function space. -/
theorem affineSpan_stableSetPolytope_eq_top [Finite V] :
    affineSpan ℝ (stableSetPolytope G) = ⊤ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let p : Option V → V → ℝ :=
    fun o ↦ Option.elim o (0 : V → ℝ) (fun v ↦ Pi.single v (1 : ℝ))
  have hp : Set.range p ⊆ stableSetPolytope G := by
    intro x hx
    rcases hx with ⟨o, rfl⟩
    cases o with
    | none =>
        -- The origin comes from the empty stable set.
        have h0 : stableSetIndicator (∅ : Finset V) ∈ stableSetPolytope G :=
          stableSetIndicator_mem_stableSetPolytope G
            (by simp : G.IsIndepSet (∅ : Finset V))
        simpa [p, stableSetIndicator_empty] using h0
    | some v =>
        simpa [p] using single_mem_stableSetPolytope G v
  have hp_affine : AffineIndependent ℝ p := by
    -- The chosen family is exactly the origin plus the coordinate unit vectors.
    simpa [p] using (affineIndependentNoneOrSingle (V := V))
  have htop : affineSpan ℝ (Set.range p) = ⊤ := by
    -- The family has `|V| + 1` points in an ambient space of dimension `|V|`.
    have hcard : Fintype.card (Option V) = Fintype.card V + 1 := by
      simp
    exact hp_affine.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      rw [Module.finrank_fintype_fun_eq_card]
      exact hcard)
  have hmono : affineSpan ℝ (Set.range p) ≤ affineSpan ℝ (stableSetPolytope G) :=
    affineSpan_mono ℝ hp
  -- A superset of a spanning affine family has full affine span.
  exact top_unique (by simpa [htop] using hmono)

/-- A dot-product inequality that holds on every stable-set vertex holds
on the whole stable-set polytope. -/
lemma dotProduct_le_of_mem_stableSetPolytope [Fintype V]
    {c : V → ℝ} {δ : ℝ}
    (hvertex : ∀ s : Finset V, G.IsIndepSet s → c ⬝ᵥ stableSetIndicator s ≤ δ)
    {x : V → ℝ} (hx : x ∈ stableSetPolytope G) :
    c ⬝ᵥ x ≤ δ := by
  classical
  let H : Set (V → ℝ) := {y : V → ℝ | c ⬝ᵥ y ≤ δ}
  have hconvex : Convex ℝ H := by
    -- A dot-product inequality cuts out a linear halfspace.
    simpa [H, dotProductBilin_apply_apply] using
      convex_halfSpace_le (dotProductBilin ℝ ℝ c).isLinear δ
  have hsubset : convexHull ℝ (stableSetVertices G) ⊆ H := by
    refine convexHull_min ?_ hconvex
    intro y hy
    rw [mem_stableSetVertices_iff] at hy
    rcases hy with ⟨s, hs, rfl⟩
    exact hvertex s hs
  rw [stableSetPolytope_eq_convexHull] at hx
  exact hsubset hx

/-- Summing the coordinates of a stable-set indicator counts its support. -/
lemma sum_stableSetIndicator_eq_card [Fintype V] (s : Finset V) :
    (∑ v, stableSetIndicator s v) = s.card := by
  classical
  -- Each active coordinate contributes `1`, and each inactive coordinate contributes `0`.
  simp [stableSetIndicator]

end

namespace SimpleGraph

variable {V : Type} (G : SimpleGraph V) [Fintype V]

/-- The equality face of `stableSetPolytope G` cut out by the stability-number inequality. -/
def stableSetCardinalityFace : Set (V → ℝ) :=
  {x | x ∈ stableSetPolytope G ∧ ∑ i, x i = (G.indepNum : ℝ)}

/-- Membership in `stableSetCardinalityFace G` means belonging to `stableSetPolytope G` and
saturating the stability-number inequality. -/
theorem mem_stableSetCardinalityFace_iff (x : V → ℝ) :
    x ∈ stableSetCardinalityFace G ↔ x ∈ stableSetPolytope G ∧ ∑ i, x i = (G.indepNum : ℝ) :=
  Iff.rfl

/-- The face equation in `stableSetCardinalityFace G` can be read as the all-ones dot product. -/
theorem mem_stableSetCardinalityFace_iff_one_dotProduct (x : V → ℝ) :
    x ∈ stableSetCardinalityFace G ↔
      x ∈ stableSetPolytope G ∧ (1 : V → ℝ) ⬝ᵥ x = (G.indepNum : ℝ) := by
  rw [mem_stableSetCardinalityFace_iff]
  simp [one_dotProduct]

/-- The sum of the coordinates of any point in the stable-set polytope of a finite graph is
at most its stability number, expressed using the all-ones dot product. -/
theorem one_dotProduct_le_indepNum_of_mem_stableSetPolytope {x : V → ℝ}
    (hx : x ∈ stableSetPolytope G) :
    (1 : V → ℝ) ⬝ᵥ x ≤ (G.indepNum : ℝ) := by
  -- It is enough to check the inequality on stable-set vertices and then use convexity.
  refine dotProduct_le_of_mem_stableSetPolytope G ?_ hx
  intro s hs
  calc
    (1 : V → ℝ) ⬝ᵥ stableSetIndicator s = (∑ v, stableSetIndicator s v) := by
      simp [dotProduct]
    _ = (s.card : ℝ) := sum_stableSetIndicator_eq_card s
    _ ≤ (G.indepNum : ℝ) := by
      exact_mod_cast hs.card_le_indepNum

end SimpleGraph
