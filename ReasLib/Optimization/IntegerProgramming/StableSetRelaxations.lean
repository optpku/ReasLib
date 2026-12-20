/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Edge and clique relaxations for stable sets

The edge relaxation imposes nonnegativity and bounds the sum at each edge by
one. The fractional stable-set polytope also bounds each coordinate by one
and is the slice at height one of its homogenized cone. The clique relaxation
bounds the sum on each clique by one. It equals the fractional stable-set
polytope when every finite clique has at most two vertices.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

open scoped BigOperators

@[expose] public section

section StableSetRelaxations

variable {V : Type}
variable (G : SimpleGraph V)

/-- The edge relaxation `Q(G)` consists of the nonnegative vectors satisfying
`x_u + x_v ≤ 1` on every graph edge. -/
def edge_relaxation : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → x u + x v ≤ 1}

notation "Q(" G ")" => edge_relaxation G

/-- Membership in `Q(G)` is exactly nonnegativity together with the edge
inequalities of `G`. -/
theorem mem_edge_relaxation_iff
    (x : V → ℝ) :
    x ∈ Q(G) ↔
      (∀ v, 0 ≤ x v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → x u + x v ≤ 1 :=
  Iff.rfl

/-- The fractional stable-set relaxation `FRAC(G)` is the unit cube cut out by the graph edge
inequalities. -/
def fractional_stable_set_polytope : Set (V → ℝ) :=
  {x | (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → x u + x v ≤ 1}

notation "FRAC(" G ")" => fractional_stable_set_polytope G

/-- Membership in `FRAC(G)` is exactly the box constraints
`0 ≤ x_v ≤ 1` together with the edge inequalities of `G`. -/
theorem mem_fractional_stable_set_polytope_iff
    (x : V → ℝ) :
    x ∈ FRAC(G) ↔
      (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → x u + x v ≤ 1 :=
  Iff.rfl

/-- The homogenized cone over `FRAC(G)` consists of the vectors `(x₀, x)` with
`0 ≤ x₀`, `0 ≤ x_v ≤ x₀` for every vertex and `x_u + x_v ≤ x₀` on every graph edge. -/
def fractional_stable_set_cone : Set (Option V → ℝ) :=
  {z |
    0 ≤ z none ∧
      (∀ v : V, 0 ≤ z (some v) ∧ z (some v) ≤ z none) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → z (some u) + z (some v) ≤ z none}

/-- Membership in `fractional_stable_set_cone G` is exactly the homogenized
`FRAC(G)` inequality system. -/
theorem mem_fractional_stable_set_cone_iff
    (z : Option V → ℝ) :
    z ∈ fractional_stable_set_cone G ↔
      0 ≤ z none ∧
        (∀ v : V, 0 ≤ z (some v) ∧ z (some v) ≤ z none) ∧
          ∀ ⦃u v : V⦄, G.Adj u v → z (some u) + z (some v) ≤ z none :=
  Iff.rfl

/-- A point of `FRAC(G)` gives the normalized homogenized vector `(1, x)` in
`fractional_stable_set_cone G`. -/
theorem homogenized_point_mem_fractional_stable_set_cone
    {x : V → ℝ}
    (hx : x ∈ FRAC(G)) :
    (fun i ↦ match i with
      | none => 1
      | some v => x v) ∈ fractional_stable_set_cone G := by
  rw [mem_fractional_stable_set_polytope_iff] at hx
  rcases hx with ⟨hx_box, hx_edge⟩
  rw [mem_fractional_stable_set_cone_iff]
  refine ⟨zero_le_one, ?_⟩
  refine ⟨?_, ?_⟩
  · intro v
    simpa using hx_box v
  · intro u v huv
    simpa using hx_edge huv

/-- A normalized point of `fractional_stable_set_cone G` dehomogenizes to a point of `FRAC(G)`.
-/
theorem mem_fractional_stable_set_polytope_of_mem_fractional_stable_set_cone
    {z : Option V → ℝ}
    (hz : z ∈ fractional_stable_set_cone G)
    (hz₀ : z none = 1) :
    (fun v ↦ z (some v)) ∈ FRAC(G) := by
  rw [mem_fractional_stable_set_cone_iff] at hz
  rcases hz with ⟨-, hz_box, hz_edge⟩
  rw [mem_fractional_stable_set_polytope_iff]
  refine ⟨?_, ?_⟩
  · intro v
    constructor
    · exact (hz_box v).1
    · -- Normalization turns the cone's scaled upper bound into the unit bound.
      simpa [hz₀] using (hz_box v).2
  · intro u v huv
    simpa [hz₀] using hz_edge huv

/-- The fractional stable-set relaxation is convex because its coordinate and edge bounds are
preserved by convex combinations. -/
theorem convex_fractional_stable_set_polytope :
    Convex ℝ (FRAC(G)) := by
  intro x hx y hy a b ha hb hab
  rw [mem_fractional_stable_set_polytope_iff] at hx hy ⊢
  rcases hx with ⟨hxBox, hxEdge⟩
  rcases hy with ⟨hyBox, hyEdge⟩
  refine ⟨?_, ?_⟩
  · intro v
    constructor
    · -- Convex combinations preserve coordinate nonnegativity.
      change 0 ≤ a * x v + b * y v
      nlinarith [(hxBox v).1, (hyBox v).1]
    · -- The equation `a + b = 1` preserves the unit upper bound.
      change a * x v + b * y v ≤ 1
      nlinarith [(hxBox v).2, (hyBox v).2, hab]
  · intro u v huv
    -- The edge inequalities are affine and hence survive the same combination.
    change a * x u + b * y u + (a * x v + b * y v) ≤ 1
    nlinarith [hxEdge huv, hyEdge huv, hab]

/-- The clique relaxation `K(G)` consists of the nonnegative vectors satisfying every clique
inequality of `G`. -/
def clique_relaxation : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ K : Finset V, G.IsClique K → K.sum x ≤ 1}

notation "K(" G ")" => clique_relaxation G

/-- Membership in `K(G)` is exactly nonnegativity together with all clique
inequalities of `G`. -/
theorem mem_clique_relaxation_iff
    (x : V → ℝ) :
    x ∈ K(G) ↔
      (∀ v, 0 ≤ x v) ∧
        ∀ K : Finset V, G.IsClique K → K.sum x ≤ 1 :=
  Iff.rfl

namespace SimpleGraph

/-- If every finite clique has at most two vertices, the unit-box and edge constraints
of the fractional stable-set relaxation are equivalent to the clique constraints. -/
theorem frac_eq_clique_relaxation_of_clique_card_le_two
    (hclique : ∀ K : Finset V, G.IsClique K → K.card ≤ 2) :
    FRAC(G) = K(G) := by
  classical
  ext x
  rw [mem_fractional_stable_set_polytope_iff, mem_clique_relaxation_iff]
  constructor
  · intro hx
    refine ⟨fun v ↦ (hx.1 v).1, ?_⟩
    intro K hK
    rcases Nat.eq_or_lt_of_le (hclique K hK) with hcard2 | hlt2
    · rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv, rfl⟩
      have huvAdj : G.Adj u v := isClique_pair.mp (by simpa only [Finset.coe_pair] using hK) huv
      simpa [Finset.sum_pair huv] using hx.2 huvAdj
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt2) with hcard1 | hcard0
      · rcases Finset.card_eq_one.mp hcard1 with ⟨v, rfl⟩
        simpa using (hx.1 v).2
      · have hKempty : K = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hcard0)
        simp [hKempty]
  · intro hx
    refine ⟨?_, ?_⟩
    · intro v
      have hsingle : G.IsClique ({v} : Finset V) := by
        simpa only [Finset.coe_singleton] using (isClique_singleton (G := G) v)
      exact ⟨hx.1 v, by simpa using hx.2 {v} hsingle⟩
    · intro u v huv
      have hpair : G.IsClique ({u, v} : Finset V) := by
        rw [Finset.coe_pair, isClique_pair]
        exact fun _ ↦ huv
      simpa [Finset.sum_pair huv.ne] using hx.2 {u, v} hpair

end SimpleGraph

end StableSetRelaxations

