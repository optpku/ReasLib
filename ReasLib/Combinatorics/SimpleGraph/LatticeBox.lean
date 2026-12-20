/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.Lattice
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi

/-!
# Finite lattice boxes

The radius-`L` box in the integer lattice consists of points with all coordinates
in `[-L, L]`. Its edge set consists of the lattice edges with both endpoints
inside the box, and its boundary shell is the part outside the box of radius
`L - 1`. All three sets are finite.

The boxes are nested and any pair of lattice points lies in a common box.
For positive radius, a lattice edge leaving the box must start in its boundary
shell, since a neighbor of an interior point still lies inside the box.
-/

@[expose] public section

open SimpleGraph

variable {d : ℕ}

/-- The canonical box of radius `L` in `Z^d`. -/
def boxVertices (d : ℕ) (L : ℕ) : Set (LatticePoint d) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-(L : ℤ)) (L : ℤ)}

/-- The boundary shell `B_L \ B_{L-1}` of the canonical radius-`L` box. -/
def boundaryShell (d : ℕ) (L : ℕ) : Set (LatticePoint d) :=
  boxVertices d L \ boxVertices d (L - 1)

/-- The lattice bonds with both endpoints inside the canonical radius-`L` box. -/
def boxEdges (d : ℕ) (L : ℕ) : Set (Sym2 (LatticePoint d)) :=
  {e | ∃ x ∈ boxVertices d L, ∃ y ∈ boxVertices d L, e = s(x, y) ∧ (latticeGraph d).Adj x y}

/-- The canonical box `B_L` is finite. -/
lemma boxVertices_finite (d : ℕ) (L : ℕ) :
    (boxVertices d L).Finite := by
  -- Proof comment: each coordinate ranges over the finite interval `[-L, L]`, so the whole box
  -- is a finite product of finite sets.
  exact Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-(L : ℤ)) (L : ℤ)

/-- The boundary shell of a canonical box is finite. -/
lemma boundaryShell_finite (d : ℕ) (L : ℕ) :
    (boundaryShell d L).Finite := by
  -- Proof comment: the shell is a subset of the finite box `B_L`.
  exact (boxVertices_finite d L).subset fun _ hx ↦ hx.1

/-- The canonical box-edge set is finite. -/
lemma boxEdges_finite (d : ℕ) (L : ℕ) :
    (boxEdges d L).Finite := by
  let vertexPairs : Set (LatticePoint d × LatticePoint d) :=
    boxVertices d L ×ˢ boxVertices d L
  have hPairs : vertexPairs.Finite :=
    (boxVertices_finite d L).prod (boxVertices_finite d L)
  let edgeOfPair : LatticePoint d × LatticePoint d → Sym2 (LatticePoint d) :=
    fun p ↦ s(p.1, p.2)
  have hImage : (edgeOfPair '' vertexPairs).Finite :=
    hPairs.image edgeOfPair
  -- Proof comment: every box edge comes from a pair of box vertices, so it lies in the image of
  -- the finite product `B_L × B_L`.
  refine hImage.subset ?_
  intro e he
  rcases he with ⟨x, hx, y, hy, rfl, _⟩
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Every canonical box edge is an edge of `latticeGraph d`. -/
lemma boxEdges_subset_edgeSet (d : ℕ) (L : ℕ) :
    boxEdges d L ⊆ (latticeGraph d).edgeSet := by
  -- Proof comment: `boxEdges` explicitly requires lattice adjacency of its endpoints.
  intro e he
  rcases he with ⟨x, _, y, _, rfl, hxy⟩
  simpa [SimpleGraph.mem_edgeSet] using hxy

/-- The canonical boxes are monotone in the radius. -/
lemma boxVertices_mono
    {L M : ℕ} (hLM : L ≤ M) :
    boxVertices d L ⊆ boxVertices d M := by
  intro x hx i
  rcases hx i with ⟨hlo, hhi⟩
  have hneg : -((M : ℕ) : ℤ) ≤ -((L : ℕ) : ℤ) := by
    omega
  have hpos : ((L : ℕ) : ℤ) ≤ ((M : ℕ) : ℤ) := by
    exact_mod_cast hLM
  -- Proof comment: enlarging the radius only widens the coordinate interval `[-L, L]`.
  exact ⟨le_trans hneg hlo, le_trans hhi hpos⟩

/-- One nearest-neighbor step from `B_{L-1}` still lands inside `B_L`. -/
lemma boxVertices_succ_of_adj_mem_pred
    {x y : LatticePoint d} {L : ℕ}
    (hL : 0 < L)
    (hx : x ∈ boxVertices d (L - 1))
    (hxy : (latticeGraph d).Adj x y) :
    y ∈ boxVertices d L := by
  rcases (latticeGraph_adj_iff x y).mp hxy with ⟨i, hi, hsame⟩
  intro j
  by_cases hj : j = i
  · subst j
    rcases hx i with ⟨hxlo, hxhi⟩
    have habs : |x i - y i| = (1 : ℤ) := by
      simpa [Int.natCast_natAbs] using congrArg (fun n : ℕ ↦ (n : ℤ)) hi
    have hstep : -1 ≤ x i - y i ∧ x i - y i ≤ 1 := by
      exact abs_le.mp habs.le
    -- Proof comment: the unique changed coordinate moves by at most one, so `[-(L-1), L-1]`
    -- widens to `[-L, L]`.
    have hxylow : x i - 1 ≤ y i := by omega
    have hxlow' : -((L : ℕ) : ℤ) ≤ x i - 1 := by
      have hshift : -(((L - 1 : ℕ) : ℤ)) - 1 = -((L : ℕ) : ℤ) := by
        omega
      simpa [hshift] using sub_le_sub_right hxlo 1
    have hylo : -((L : ℕ) : ℤ) ≤ y i := le_trans hxlow' hxylow
    have hxyhigh : y i ≤ x i + 1 := by omega
    have hxhigh' : x i + 1 ≤ ((L : ℕ) : ℤ) := by
      have hshift : (((L - 1 : ℕ) : ℤ)) + 1 = ((L : ℕ) : ℤ) := by
        omega
      have hxhi' : x i + 1 ≤ (((L - 1 : ℕ) : ℤ)) + 1 := by
        omega
      simpa [hshift] using hxhi'
    exact ⟨hylo, le_trans hxyhigh hxhigh'⟩
  · have hsame' : y j = x j := (hsame j hj).symm
    have hxInL : x ∈ boxVertices d L :=
      boxVertices_mono (d := d) (L := L - 1) (M := L) (Nat.sub_le _ _) hx
    simpa [hsame'] using hxInL j

/-- If an edge exits `B_L` from a vertex still inside `B_L`, then that inside endpoint lies on
the shell `B_L \ B_{L-1}`. -/
lemma mem_boundaryShell_of_adj_outside_box
    {x y : LatticePoint d} {L : ℕ}
    (hL : 0 < L)
    (hx : x ∈ boxVertices d L)
    (hy : y ∉ boxVertices d L)
    (hxy : (latticeGraph d).Adj x y) :
    x ∈ boundaryShell d L := by
  refine ⟨hx, ?_⟩
  intro hxPred
  have hyIn : y ∈ boxVertices d L :=
    boxVertices_succ_of_adj_mem_pred (d := d) hL hxPred hxy
  exact hy hyIn

/-- Any two lattice sites are contained in a common predecessor box `B_{L-1}`. -/
lemma exists_boxVertices_pred_contains_pair
    (x y : LatticePoint d) :
    ∃ L : ℕ, 0 < L ∧ x ∈ boxVertices d (L - 1) ∧ y ∈ boxVertices d (L - 1) := by
  let R : ℕ :=
    Finset.univ.sup fun i : Fin d ↦ max (Int.natAbs (x i)) (Int.natAbs (y i))
  refine ⟨R + 1, Nat.succ_pos _, ?_, ?_⟩
  · intro i
    have hsup : max (Int.natAbs (x i)) (Int.natAbs (y i)) ≤ R := by
      exact Finset.le_sup (s := Finset.univ) (f := fun j : Fin d ↦
        max (Int.natAbs (x j)) (Int.natAbs (y j))) (Finset.mem_univ i)
    have hxR : Int.natAbs (x i) ≤ R := by
      exact le_trans (le_max_left _ _) hsup
    have hxi : -((R : ℕ) : ℤ) ≤ x i ∧ x i ≤ ((R : ℕ) : ℤ) := by
      omega
    -- Proof comment: the sup over coordinate absolute values bounds the `i`-th coordinate.
    simpa [R] using hxi
  · intro i
    have hsup : max (Int.natAbs (x i)) (Int.natAbs (y i)) ≤ R := by
      exact Finset.le_sup (s := Finset.univ) (f := fun j : Fin d ↦
        max (Int.natAbs (x j)) (Int.natAbs (y j))) (Finset.mem_univ i)
    have hyR : Int.natAbs (y i) ≤ R := by
      exact le_trans (le_max_right _ _) hsup
    have hyi : -((R : ℕ) : ℤ) ≤ y i ∧ y i ≤ ((R : ℕ) : ℤ) := by
      omega
    -- Proof comment: the same radius works for the second root.
    simpa [R] using hyi
