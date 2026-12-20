/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CompleteGraphEdges
public import ReasLib.LinearAlgebra.Basis.SumCoords
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# The Hamiltonian path polytope

The Hamiltonian path polytope of a complete graph is the convex hull of the edge
incidence vectors obtained from permutations of its vertices. Each path on `n`
vertices has `n - 1` edges. For `n ≥ 2`, differences of path incidence vectors
span the zero-sum subspace, so the affine span is exactly the hyperplane with
coordinate sum `n - 1`. The module computes its dimension and proves how incidence
vectors behave under vertex relabeling and path reversal.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.7.
-/

open scoped BigOperators

@[expose] public section

noncomputable section

namespace HamiltonianPathPolytope

/-- A path index is also a valid left endpoint position in the tour. -/
private lemma pathEdgeLeftPosition_lt
    {n : ℕ} (k : Fin (n - 1)) : k.1 < n := by
  omega

/-- The successor of a path index is a valid right endpoint position. -/
private lemma pathEdgeRightPosition_lt
    {n : ℕ} (k : Fin (n - 1)) : k.1 + 1 < n := by
  omega

/-- The first position of the `k`-th path edge, with value `k.val`. -/
def leftPosition {n : ℕ} (k : Fin (n - 1)) : Fin n :=
  ⟨k.1, by exact pathEdgeLeftPosition_lt k⟩

/-- The second position of the `k`-th path edge, with value `k.val + 1`. -/
def rightPosition {n : ℕ} (k : Fin (n - 1)) : Fin n :=
  ⟨k.1 + 1, by exact pathEdgeRightPosition_lt k⟩

end HamiltonianPathPolytope

open HamiltonianPathPolytope

/-- Consecutive positions in a permutation always determine a non-diagonal
edge of the complete graph. -/
private theorem path_edge_not_isDiag {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    ¬ (s(σ (leftPosition k), σ (rightPosition k)) : Sym2 (Fin n)).IsDiag := by
  -- Consecutive positions are distinct, and a permutation preserves that distinction.
  rw [Sym2.mk_isDiag_iff]
  intro hdiag
  have hpos : leftPosition k = rightPosition k := σ.injective hdiag
  have hval := congrArg Fin.val hpos
  have hk : k.1 < n - 1 := k.2
  simp [leftPosition, rightPosition] at hval

/-- The `k`-th edge of the path encoded by `σ`. -/
def path_edge_of_index {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    complete_graph_edges n :=
  have hk := k.2
  ⟨s(σ ⟨k.1, by omega⟩, σ ⟨k.1 + 1, by omega⟩),
    by exact path_edge_not_isDiag σ k⟩

/-- The set of all edges appearing in the Hamiltonian path encoded by `σ`,
enumerated by consecutive positions. -/
def hamiltonian_path_edge_finset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset (complete_graph_edges n) :=
  Finset.univ.image (path_edge_of_index σ)

/-- The edge `e` belongs to the Hamiltonian path determined by the permutation `σ` when it
appears among the `n - 1` consecutive edges of `σ`. -/
def is_hamiltonian_path_edge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : complete_graph_edges n) : Prop :=
  e ∈ hamiltonian_path_edge_finset σ

/-- The incidence vector of the Hamiltonian path of the complete graph on `Fin n` determined by
the permutation `σ`. -/
def hamiltonian_path_incidence_vector {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    complete_graph_edges n → ℝ :=
  fun e ↦ if e ∈ hamiltonian_path_edge_finset σ then 1 else 0

/-- The Hamiltonian-path polytope of the complete graph on `n` vertices is the convex hull of the
incidence vectors of Hamiltonian paths induced by permutations of the vertex set. -/
def hamiltonian_path_polytope (n : ℕ) : Set (complete_graph_edges n → ℝ) :=
  convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hamiltonian_path_incidence_vector σ)

/-- The Hamiltonian-path polytope is the convex hull of the permutation-induced
Hamiltonian-path incidence vectors. -/
theorem hamiltonian_path_polytope_eq_convexHull (n : ℕ) :
    hamiltonian_path_polytope n =
      convexHull ℝ
        (Set.range fun σ : Equiv.Perm (Fin n) ↦ hamiltonian_path_incidence_vector σ) := by
  rfl

/-- Every witness for `is_hamiltonian_path_edge` comes from one of the
`n - 1` consecutive position pairs. -/
theorem is_hamiltonian_path_edge_iff_exists_index {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : complete_graph_edges n) :
    is_hamiltonian_path_edge σ e ↔ ∃ k : Fin (n - 1), path_edge_of_index σ k = e := by
  simp [is_hamiltonian_path_edge, hamiltonian_path_edge_finset]

/-- Distinct consecutive positions define distinct path edges. -/
theorem path_edge_of_index_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (path_edge_of_index σ) := by
  intro i j hij
  have hval :
      s(σ (leftPosition i), σ (rightPosition i)) =
        s(σ (leftPosition j), σ (rightPosition j)) := by
    exact congrArg Subtype.val hij
  rw [Sym2.eq_iff] at hval
  rcases hval with hpair | hpair
  · -- If the ordered pairs agree, then the left endpoints already determine the index.
    have hleft :
        leftPosition i = leftPosition j := σ.injective hpair.1
    have hleft_val : i.1 = j.1 := by
      simpa [leftPosition] using congrArg Fin.val hleft
    exact Fin.ext hleft_val
  · -- The swapped case would force two consecutive positions to overlap inconsistently.
    have hleft :
        leftPosition i = rightPosition j := σ.injective hpair.1
    have hright :
        rightPosition i = leftPosition j := σ.injective hpair.2
    have hleft_val := congrArg Fin.val hleft
    have hright_val := congrArg Fin.val hright
    have hi : i.1 < n - 1 := i.2
    have hj : j.1 < n - 1 := j.2
    simp [leftPosition, rightPosition] at hleft_val hright_val
    omega

/-- The path-edge finset has exactly `n - 1` elements. -/
theorem hamiltonian_path_edge_finset_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (hamiltonian_path_edge_finset σ).card = n - 1 := by
  -- The path edges are the image of all `n - 1` consecutive indices under an injective map.
  rw [hamiltonian_path_edge_finset]
  rw [Finset.card_image_of_injective _ (path_edge_of_index_injective σ)]
  simp

/-- Every Hamiltonian-path incidence vector of the complete graph on `n` vertices has exactly
`n - 1` edges. -/
theorem hamiltonian_path_incidence_vector_sum (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∑ e, hamiltonian_path_incidence_vector σ e = ((n - 1 : ℕ) : ℝ) := by
  -- Summing the `0/1` incidence coordinates counts the edges in the underlying path.
  calc
    ∑ e, hamiltonian_path_incidence_vector σ e = (hamiltonian_path_edge_finset σ).card := by
      simp [hamiltonian_path_incidence_vector]
    _ = ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hamiltonian_path_edge_finset_card σ

/-- Every point of the Hamiltonian-path polytope of the complete graph on `n` vertices lies in the
hyperplane where the sum of the edge coordinates is `n - 1`. -/
theorem hamiltonian_path_polytope_subset_constant_sum_hyperplane (n : ℕ) :
    hamiltonian_path_polytope n ⊆
      {x : complete_graph_edges n → ℝ | ∑ e, x e = ((n - 1 : ℕ) : ℝ)} :=
  by
  -- The defining vertices satisfy the equation, and the equation cuts out a convex hyperplane.
  rw [hamiltonian_path_polytope_eq_convexHull]
  refine convexHull_min ?_ ?_
  · intro x hx
    rcases hx with ⟨σ, rfl⟩
    simpa using hamiltonian_path_incidence_vector_sum n σ
  · simpa using
      (convex_hyperplane ((Pi.basisFun ℝ (complete_graph_edges n)).sumCoords).isLinear
        (((n - 1 : ℕ) : ℝ)))

/-- The distinguished reference edge `{0,1}` is non-diagonal once
`n ≥ 2`. -/
private theorem reference_edge_not_isDiag {n : ℕ} (hn : 2 ≤ n) :
    ¬ (s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) : Sym2 (Fin n)).IsDiag := by
  -- The distinguished endpoints are visibly different.
  rw [Sym2.mk_isDiag_iff]
  intro hdiag
  have hval := congrArg Fin.val hdiag
  norm_num at hval

/-- The distinguished reference edge `{0,1}` in the complete graph on
`Fin n`. -/
def reference_edge (n : ℕ) (hn : 2 ≤ n) : complete_graph_edges n :=
  ⟨s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)),
    by exact reference_edge_not_isDiag hn⟩

/-- The direction of the affine span is contained in the zero-sum
hyperplane determined by the edge-coordinate sum. -/
theorem hamiltonian_path_polytope_direction_le_sumCoords_ker (n : ℕ) :
    (affineSpan ℝ (hamiltonian_path_polytope n)).direction ≤
      LinearMap.ker (Pi.basisFun ℝ (complete_graph_edges n)).sumCoords := by
  let sumCoords := (Pi.basisFun ℝ (complete_graph_edges n)).sumCoords
  let x₀ : complete_graph_edges n → ℝ :=
    hamiltonian_path_incidence_vector (Equiv.refl (Fin n))
  let H : AffineSubspace ℝ (complete_graph_edges n → ℝ) :=
    AffineSubspace.mk' (k := ℝ) (P := complete_graph_edges n → ℝ) x₀ (LinearMap.ker sumCoords)
  have hx₀_mem : x₀ ∈ hamiltonian_path_polytope n := by
    -- The identity permutation contributes one generating vertex of the polytope.
    rw [hamiltonian_path_polytope_eq_convexHull]
    change hamiltonian_path_incidence_vector (Equiv.refl (Fin n)) ∈
      convexHull ℝ
        (Set.range fun σ : Equiv.Perm (Fin n) ↦ hamiltonian_path_incidence_vector σ)
    exact subset_convexHull ℝ _ (Set.mem_range_self (Equiv.refl (Fin n)))
  have hx₀_sum : sumCoords x₀ = ((n - 1 : ℕ) : ℝ) := by
    simpa [sumCoords, x₀] using hamiltonian_path_incidence_vector_sum n (Equiv.refl (Fin n))
  have hpoly_mem_H : hamiltonian_path_polytope n ⊆ H := by
    intro x hx
    change x ∈ AffineSubspace.mk' x₀ (LinearMap.ker sumCoords)
    rw [AffineSubspace.mem_mk']
    have hx_sum : sumCoords x = ((n - 1 : ℕ) : ℝ) := by
      simpa [sumCoords] using hamiltonian_path_polytope_subset_constant_sum_hyperplane n hx
    -- Equal coordinate sums make the difference lie in the kernel.
    change sumCoords (x - x₀) = 0
    rw [LinearMap.map_sub, hx_sum, hx₀_sum, sub_self]
  have h_aff : affineSpan ℝ (hamiltonian_path_polytope n) ≤ H := by
    exact affineSpan_le.2 hpoly_mem_H
  simpa [H, sumCoords] using
    (AffineSubspace.direction_le h_aff)

/-- Relabeling the vertices relabels every consecutive edge of the
associated Hamiltonian path. -/
theorem path_edge_of_index_relabel {n : ℕ} (π ρ : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    path_edge_of_index (ρ.trans π) k = relabel_edge π (path_edge_of_index ρ k) := by
  -- This is the concrete bridge from a relabeled vertex order to the induced edge coordinate.
  apply Subtype.ext
  simp [path_edge_of_index, relabel_edge, Sym2.map_mk]

/-- Relabeling vertices preserves Hamiltonian-path edge membership after
transporting the queried edge by the same permutation. -/
theorem is_hamiltonian_path_edge_relabel_iff {n : ℕ} (π ρ : Equiv.Perm (Fin n))
    (e : complete_graph_edges n) :
    is_hamiltonian_path_edge (ρ.trans π) (relabel_edge π e) ↔ is_hamiltonian_path_edge ρ e := by
  -- Membership is witnessed by one consecutive index, and the previous lemma transports that
  -- witness exactly.
  rw [is_hamiltonian_path_edge_iff_exists_index, is_hamiltonian_path_edge_iff_exists_index]
  constructor
  · rintro ⟨k, hk⟩
    use k
    apply (relabel_edge π).injective
    simpa [path_edge_of_index_relabel] using hk
  · rintro ⟨k, hk⟩
    use k
    simpa [path_edge_of_index_relabel] using congrArg (relabel_edge π) hk

/-- The Hamiltonian-path incidence vector is equivariant under relabeling
of the vertices. -/
theorem hamiltonian_path_incidence_vector_relabel_apply {n : ℕ} (π ρ : Equiv.Perm (Fin n))
    (e : complete_graph_edges n) :
    hamiltonian_path_incidence_vector (ρ.trans π) (relabel_edge π e) =
      hamiltonian_path_incidence_vector ρ e := by
  by_cases he : is_hamiltonian_path_edge ρ e
  · -- When the edge is present before relabeling, it is present after relabeling as well.
    have hrel : is_hamiltonian_path_edge (ρ.trans π) (relabel_edge π e) :=
      (is_hamiltonian_path_edge_relabel_iff π ρ e).2 he
    have he' : e ∈ hamiltonian_path_edge_finset ρ := by
      simpa [is_hamiltonian_path_edge] using he
    have hrel' : relabel_edge π e ∈ hamiltonian_path_edge_finset (ρ.trans π) := by
      simpa [is_hamiltonian_path_edge] using hrel
    simp [hamiltonian_path_incidence_vector, he', hrel']
  · -- The absent-edge case transports in the same way.
    have hrel : ¬ is_hamiltonian_path_edge (ρ.trans π) (relabel_edge π e) := by
      intro h
      exact he ((is_hamiltonian_path_edge_relabel_iff π ρ e).1 h)
    have he' : e ∉ hamiltonian_path_edge_finset ρ := by
      simpa [is_hamiltonian_path_edge] using he
    have hrel' : relabel_edge π e ∉ hamiltonian_path_edge_finset (ρ.trans π) := by
      simpa [is_hamiltonian_path_edge] using hrel
    simp [hamiltonian_path_incidence_vector, he', hrel']

/-- A vertex relabeling that fixes `0` and `1` also fixes the reference
edge `{0,1}`. -/
private theorem relabel_reference_edge_of_fixes_zero_one {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (h0 : π (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩)
    (h1 : π (⟨1, by omega⟩ : Fin n) = ⟨1, by omega⟩) :
    relabel_edge π (reference_edge n hn) = reference_edge n hn := by
  -- Relabeling sends the unordered pair `{0,1}` to `{π 0, π 1}`, so fixing both endpoints fixes
  -- the distinguished reference coordinate itself.
  apply Subtype.ext
  simp [relabel_edge, reference_edge, h0, h1, Sym2.map_mk]

/-- Every non-reference edge either contains `0`, contains `1`,
or is disjoint from `{0, 1}`. -/
private theorem nonreference_edge_cases
    (n : ℕ) (hn : 2 ≤ n) (e : complete_graph_edges n) (href : e ≠ reference_edge n hn) :
    (∃ v : Fin n, v ≠ (⟨1, by omega⟩ : Fin n) ∧ e.1 = s((⟨0, by omega⟩ : Fin n), v)) ∨
      (∃ v : Fin n, v ≠ (⟨0, by omega⟩ : Fin n) ∧ e.1 = s((⟨1, by omega⟩ : Fin n), v)) ∨
      ∃ u v : Fin n,
        u ≠ (⟨0, by omega⟩ : Fin n) ∧ u ≠ (⟨1, by omega⟩ : Fin n) ∧
          v ≠ (⟨0, by omega⟩ : Fin n) ∧ v ≠ (⟨1, by omega⟩ : Fin n) ∧ e.1 = s(u, v) := by
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  let u := e.1.out.1
  let v := e.1.out.2
  have huv : s(u, v) = e.1 := e.1.out_eq
  -- Split first by whether one endpoint is `0`; if so, the edge is of the `{0, *}` type unless
  -- it is exactly the excluded reference edge.
  by_cases hu0 : u = zero
  · refine Or.inl ?_
    refine ⟨v, ?_, ?_⟩
    · intro hv1
      apply href
      apply Subtype.ext
      simpa [reference_edge, zero, one, hu0, hv1] using huv.symm
    · simpa [zero, hu0] using huv.symm
  · by_cases hv0 : v = zero
    · refine Or.inl ?_
      refine ⟨u, ?_, ?_⟩
      · intro hu1
        apply href
        apply Subtype.ext
        have huv0 : e.1 = s(u, zero) := by
          simpa [hv0, zero] using huv.symm
        have hswap : s(u, zero) = s(zero, one) := by
          simp [hu1, zero, one]
        simpa [reference_edge, zero, one] using huv0.trans hswap
      · have huv0 : e.1 = s(u, zero) := by
          simpa [hv0, zero] using huv.symm
        simpa [zero] using huv0.trans (Sym2.eq_swap : s(u, zero) = s(zero, u))
    · -- Once both endpoints avoid `0`, split by whether one endpoint is `1`.
      by_cases hu1 : u = one
      · refine Or.inr <| Or.inl ?_
        refine ⟨v, ?_, ?_⟩
        · exact hv0
        · simpa [one, hu1] using huv.symm
      · by_cases hv1 : v = one
        · refine Or.inr <| Or.inl ?_
          refine ⟨u, ?_, ?_⟩
          · exact hu0
          · have huv1 : e.1 = s(u, one) := by
              simpa [hv1, one] using huv.symm
            simpa [one] using huv1.trans (Sym2.eq_swap : s(u, one) = s(one, u))
        · refine Or.inr <| Or.inr ?_
          exact ⟨u, v, hu0, hu1, hv0, hv1, huv.symm⟩

/-- The standard edge `{0, last}` of the cycle
`0, 1, ..., n - 1, 0`. -/
private theorem standard_last_edge_not_isDiag {n : ℕ} (hn : 3 ≤ n) :
    ¬ (s((⟨0, by omega⟩ : Fin n), (⟨n - 1, by omega⟩ : Fin n)) : Sym2 (Fin n)).IsDiag := by
  -- The endpoints `0` and `n - 1` are distinct once `n ≥ 3`.
  rw [Sym2.mk_isDiag_iff]
  intro hdiag
  have hval := congrArg Fin.val hdiag
  simp at hval
  omega

/-- The wraparound edge `{0, n - 1}` of the cycle `0, 1, ..., n - 1, 0`. -/
private def standard_last_edge (n : ℕ) (hn : 3 ≤ n) : complete_graph_edges n :=
  ⟨s((⟨0, by omega⟩ : Fin n), (⟨n - 1, by omega⟩ : Fin n)), standard_last_edge_not_isDiag hn⟩

/-- The standard edge `{1, 2}` is non-diagonal once `n ≥ 3`. -/
private theorem standard_one_two_edge_not_isDiag {n : ℕ} (hn : 3 ≤ n) :
    ¬ (s((⟨1, by omega⟩ : Fin n), (⟨2, by omega⟩ : Fin n)) : Sym2 (Fin n)).IsDiag := by
  -- The explicit vertices `1` and `2` are distinct in the required range.
  rw [Sym2.mk_isDiag_iff]
  intro hdiag
  have hval := congrArg Fin.val hdiag
  norm_num at hval

/-- The standard edge `{1, 2}` used for the second cut of the fixed
Hamiltonian tour. -/
private def standard_one_two_edge (n : ℕ) (hn : 3 ≤ n) : complete_graph_edges n :=
  ⟨s((⟨1, by omega⟩ : Fin n), (⟨2, by omega⟩ : Fin n)), standard_one_two_edge_not_isDiag hn⟩

/-- The standard edge `{2, 3}` is non-diagonal once `n ≥ 4`. -/
private theorem standard_two_three_edge_not_isDiag {n : ℕ} (hn : 4 ≤ n) :
    ¬ (s((⟨2, by omega⟩ : Fin n), (⟨3, by omega⟩ : Fin n)) : Sym2 (Fin n)).IsDiag := by
  -- The explicit vertices `2` and `3` are distinct in the required range.
  rw [Sym2.mk_isDiag_iff]
  intro hdiag
  have hval := congrArg Fin.val hdiag
  norm_num at hval

/-- The standard edge `{2, 3}` used for edges disjoint from the
reference edge. -/
private def standard_two_three_edge (n : ℕ) (hn : 4 ≤ n) : complete_graph_edges n :=
  ⟨s((⟨2, by omega⟩ : Fin n), (⟨3, by omega⟩ : Fin n)), standard_two_three_edge_not_isDiag hn⟩

/-- In the identity ordering, the first path edge is the reference edge
`{0, 1}`. -/
private theorem path_edge_of_index_refl_zero_eq_reference_edge {n : ℕ} (hn : 2 ≤ n) :
    path_edge_of_index (Equiv.refl (Fin n)) (⟨0, by omega⟩ : Fin (n - 1)) =
      reference_edge n hn := by
  -- The identity permutation starts with the consecutive vertices `0` and `1`.
  apply Subtype.ext
  simp [path_edge_of_index, reference_edge]

/-- Every non-wraparound edge of the fixed cycle
`0, 1, ..., n - 1, 0` agrees with the corresponding shifted edge of the identity path. -/
private theorem path_edge_of_index_finRotate_eq_path_edge_of_index_refl_succ {n : ℕ}
    (hn : 3 ≤ n) (k : ℕ) (hk : k < n - 2) :
    path_edge_of_index (finRotate n) (⟨k, by omega⟩ : Fin (n - 1)) =
      path_edge_of_index (Equiv.refl (Fin n)) (⟨k + 1, by omega⟩ : Fin (n - 1)) := by
  -- The rotated cycle and the identity path share all interior consecutive edges after shifting
  -- the index by one.
  apply Subtype.ext
  simp only [path_edge_of_index, finRotate_apply,
    Equiv.refl_apply, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  left
  constructor
  · -- The left endpoint advances from `k` to `k + 1` without wrapping.
    simp only [Fin.add_def, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.mk.injEq]
    have hmod : (k + 1) % n = k + 1 := by
      rw [Nat.mod_eq_of_lt]
      omega
    exact hmod
  · -- The right endpoint advances from `k + 1` to `k + 2`, still before the wraparound.
    simp only [Fin.add_def, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.mk.injEq]
    have hmod : (k + 1 + 1) % n = k + 1 + 1 := by
      rw [Nat.mod_eq_of_lt]
      omega
    exact hmod

/-- The final edge of the rotated fixed cycle is exactly `{0, last}`. -/
private theorem path_edge_of_index_finRotate_last_eq_standard_last_edge {n : ℕ} (hn : 3 ≤ n) :
    path_edge_of_index (finRotate n) (⟨n - 2, by omega⟩ : Fin (n - 1)) =
      standard_last_edge n hn := by
  -- The last consecutive pair of the rotated cycle is the unique wraparound from `last` back to
  -- `0`.
  apply Subtype.ext
  simp only [path_edge_of_index, finRotate_apply,
    standard_last_edge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  right
  constructor
  · -- The first endpoint is `last = n - 1`.
    simp only [Fin.add_def, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.mk.injEq]
    rw [Nat.mod_eq_of_lt]
    · omega
    · omega
  · -- The second endpoint wraps back to `0`.
    have hsum : n - 2 + 1 + 1 = n := by
      omega
    simp [Fin.add_def, hsum]

/-- Rotating the fixed cycle sends `{0, last}` to the reference edge
`{0, 1}`. -/
private theorem relabel_standard_last_edge_by_finRotate {n : ℕ} (hn : 3 ≤ n) :
    relabel_edge (finRotate n) (standard_last_edge n hn) = reference_edge n (by omega) := by
  -- The wraparound edge becomes the first edge of the rotated order.
  apply Subtype.ext
  simp only [relabel_edge, finRotate_apply, Fin.add_def, Fin.coe_ofNat_eq_mod,
    Nat.add_mod_mod, finRotate_symm_apply, standard_last_edge, Equiv.coe_fn_mk,
    Sym2.map_mk, zero_add, reference_edge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Fin.mk.injEq, Nat.one_mod_eq_zero_iff, Prod.swap_prod_mk]
  right
  constructor
  · -- The endpoint `1` stays fixed modulo `n` because `n ≥ 3`.
    have hmod : 1 % n = 1 := by
      rw [Nat.mod_eq_of_lt]
      omega
    exact hmod
  · -- The endpoint `last + 1` wraps back to `0`.
    have hsum : n - 1 + 1 = n := by
      omega
    simp [hsum]

/-- Rotating the reference edge `{0, 1}` yields the standard edge
`{1, 2}`. -/
private theorem relabel_reference_edge_by_finRotate {n : ℕ} (hn : 3 ≤ n) :
    relabel_edge (finRotate n) (reference_edge n (by omega)) = standard_one_two_edge n hn := by
  -- One application of `finRotate` advances both endpoints by one without wrapping.
  apply Subtype.ext
  simp only [relabel_edge, finRotate_apply, Fin.add_def, Fin.coe_ofNat_eq_mod,
    Nat.add_mod_mod, finRotate_symm_apply, reference_edge, Equiv.coe_fn_mk, Sym2.map_mk,
    zero_add, Nat.reduceAdd, standard_one_two_edge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Fin.mk.injEq, Prod.swap_prod_mk]
  left
  constructor
  · have hmod : 1 % n = 1 := by
      rw [Nat.mod_eq_of_lt]
      omega
    simpa using hmod
  · have hmod : 2 % n = 2 := by
      rw [Nat.mod_eq_of_lt]
      omega
    simpa using hmod

/-- Rotating `{1, 2}` once yields `{2, 3}` in the fixed cycle. -/
private theorem relabel_standard_one_two_edge_by_finRotate {n : ℕ} (hn : 4 ≤ n) :
    relabel_edge (finRotate n) (standard_one_two_edge n (by omega)) =
      standard_two_three_edge n hn := by
  -- With `n ≥ 4`, both endpoints stay away from the wraparound and simply advance by one.
  apply Subtype.ext
  simp only [relabel_edge, finRotate_apply, Fin.add_def, Fin.coe_ofNat_eq_mod,
    Nat.add_mod_mod, finRotate_symm_apply, standard_one_two_edge, Equiv.coe_fn_mk,
    Sym2.map_mk, Nat.reduceAdd, standard_two_three_edge, Sym2.eq, Sym2.rel_iff',
    Prod.mk.injEq, Fin.mk.injEq, Prod.swap_prod_mk]
  left
  constructor
  · have hmod : 2 % n = 2 := by
      rw [Nat.mod_eq_of_lt]
      omega
    simpa using hmod
  · have hmod : 3 % n = 3 := by
      rw [Nat.mod_eq_of_lt]
      omega
    simpa using hmod

/-- Transporting a proved basis-difference identity along a vertex
relabeling transports both incidence vectors and both basis coordinates. -/
private theorem transport_incidence_difference
    {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {e₁ e₂ : complete_graph_edges n}
    (π : Equiv.Perm (Fin n))
    (hdiff :
      hamiltonian_path_incidence_vector σ - hamiltonian_path_incidence_vector τ =
        Pi.basisFun ℝ (complete_graph_edges n) e₁ -
          Pi.basisFun ℝ (complete_graph_edges n) e₂) :
    hamiltonian_path_incidence_vector (σ.trans π) -
        hamiltonian_path_incidence_vector (τ.trans π) =
      Pi.basisFun ℝ (complete_graph_edges n) (relabel_edge π e₁) -
        Pi.basisFun ℝ (complete_graph_edges n) (relabel_edge π e₂) := by
  -- Evaluate the known identity on the inverse-relabeled coordinate and rewrite both sides by
  -- equivariance of the incidence vector and of the basis functions.
  ext d
  have hσ :=
    hamiltonian_path_incidence_vector_relabel_apply π σ ((relabel_edge π).symm d)
  have hτ :=
    hamiltonian_path_incidence_vector_relabel_apply π τ ((relabel_edge π).symm d)
  rw [(relabel_edge π).apply_symm_apply] at hσ hτ
  have hb₁ :
      Pi.basisFun ℝ (complete_graph_edges n) e₁ ((relabel_edge π).symm d) =
        Pi.basisFun ℝ (complete_graph_edges n) (relabel_edge π e₁) d := by
    by_cases h : relabel_edge π e₁ = d
    · have h' : e₁ = (relabel_edge π).symm d := by
        have h'' := congrArg (fun x => (relabel_edge π).symm x) h
        simpa using h''
      simp [Pi.basisFun_apply, h']
    · have h' : e₁ ≠ (relabel_edge π).symm d := by
        intro h'
        apply h
        simp [h']
      simp [Pi.basisFun_apply, h, h']
  have hb₂ :
      Pi.basisFun ℝ (complete_graph_edges n) e₂ ((relabel_edge π).symm d) =
        Pi.basisFun ℝ (complete_graph_edges n) (relabel_edge π e₂) d := by
    by_cases h : relabel_edge π e₂ = d
    · have h' : e₂ = (relabel_edge π).symm d := by
        have h'' := congrArg (fun x => (relabel_edge π).symm x) h
        simpa using h''
      simp [Pi.basisFun_apply, h']
    · have h' : e₂ ≠ (relabel_edge π).symm d := by
        intro h'
        apply h
        simp [h']
      simp [Pi.basisFun_apply, h, h']
  have hcoord :=
    congrArg (fun f : complete_graph_edges n → ℝ ↦ f ((relabel_edge π).symm d)) hdiff
  calc
    hamiltonian_path_incidence_vector (σ.trans π) d -
        hamiltonian_path_incidence_vector (τ.trans π) d
      = hamiltonian_path_incidence_vector σ ((relabel_edge π).symm d) -
          hamiltonian_path_incidence_vector τ ((relabel_edge π).symm d) := by
            rw [hσ, hτ]
    _ = Pi.basisFun ℝ (complete_graph_edges n) e₁ ((relabel_edge π).symm d) -
          Pi.basisFun ℝ (complete_graph_edges n) e₂ ((relabel_edge π).symm d) := by
            simpa [Pi.sub_apply] using hcoord
    _ = Pi.basisFun ℝ (complete_graph_edges n) (relabel_edge π e₁) d -
          Pi.basisFun ℝ (complete_graph_edges n) (relabel_edge π e₂) d := by
            rw [hb₁, hb₂]

/-- Rotating the identity order
replaces the reference edge by the wraparound edge in its Hamiltonian-path edge finset. -/
private theorem hamiltonian_path_edge_finset_finRotate_eq {n : ℕ} (hn3 : 3 ≤ n) (hn2 : 2 ≤ n) :
    hamiltonian_path_edge_finset (finRotate n) =
      insert (standard_last_edge n hn3)
        ((hamiltonian_path_edge_finset (Equiv.refl (Fin n))).erase (reference_edge n hn2)) := by
  have hlastIndexLt : n - 2 < n - 1 := by omega
  let lastIndex : Fin (n - 1) := ⟨n - 2, hlastIndexLt⟩
  have hzeroIndexLt : 0 < n - 1 := by omega
  let zeroIndex : Fin (n - 1) := ⟨0, hzeroIndexLt⟩
  -- Compare membership by translating every edge back to its unique consecutive index.
  ext e
  rw [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro he
    rcases (is_hamiltonian_path_edge_iff_exists_index (finRotate n) e).1 he with
      ⟨k, hk⟩
    by_cases hlast : k.1 = n - 2
    · left
      have hklast : k = lastIndex := Fin.ext hlast
      calc
        e = path_edge_of_index (finRotate n) k := hk.symm
        _ = path_edge_of_index (finRotate n) lastIndex :=
          congrArg (path_edge_of_index (finRotate n)) hklast
        _ = standard_last_edge n hn3 := by
          simpa [lastIndex] using path_edge_of_index_finRotate_last_eq_standard_last_edge hn3
    · right
      have hklt : k.1 < n - 2 := by omega
      have hjLt : k.1 + 1 < n - 1 := by omega
      let j : Fin (n - 1) := ⟨k.1 + 1, hjLt⟩
      have hshift :=
        path_edge_of_index_finRotate_eq_path_edge_of_index_refl_succ hn3 k.1 hklt
      have hjedge : path_edge_of_index (Equiv.refl (Fin n)) j = e := by
        have hshift' :
            path_edge_of_index (Equiv.refl (Fin n)) j =
              path_edge_of_index (finRotate n) k := by
          simpa [j] using hshift.symm
        exact hshift'.trans hk
      constructor
      · intro href
        have hzero := path_edge_of_index_refl_zero_eq_reference_edge hn2
        have hzero' :
            path_edge_of_index (Equiv.refl (Fin n)) zeroIndex = reference_edge n hn2 := by
          simpa [zeroIndex] using hzero
        have hjzero : j = zeroIndex :=
          path_edge_of_index_injective (Equiv.refl (Fin n))
            (hjedge.trans (href.trans hzero'.symm))
        have hjzeroVal := congrArg Fin.val hjzero
        simp [j, zeroIndex] at hjzeroVal
      · exact (is_hamiltonian_path_edge_iff_exists_index (Equiv.refl (Fin n)) e).2
          ⟨j, hjedge⟩
  · rintro (hlast | ⟨href, he⟩)
    · have hlastEdge : path_edge_of_index (finRotate n) lastIndex = e := by
        simpa [lastIndex] using
          (path_edge_of_index_finRotate_last_eq_standard_last_edge hn3).trans hlast.symm
      exact (is_hamiltonian_path_edge_iff_exists_index (finRotate n) e).2
        ⟨lastIndex, hlastEdge⟩
    · rcases (is_hamiltonian_path_edge_iff_exists_index (Equiv.refl (Fin n)) e).1 he with
        ⟨j, hj⟩
      have hjne : j.1 ≠ 0 := by
        intro hjzero
        have hjzeroFin : j = zeroIndex := Fin.ext hjzero
        apply href
        calc
          e = path_edge_of_index (Equiv.refl (Fin n)) j := hj.symm
          _ = path_edge_of_index (Equiv.refl (Fin n)) zeroIndex :=
            congrArg (path_edge_of_index (Equiv.refl (Fin n))) hjzeroFin
          _ = reference_edge n hn2 := by
            simpa [zeroIndex] using path_edge_of_index_refl_zero_eq_reference_edge hn2
      have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hjne
      have hklt : j.1 - 1 < n - 2 := by omega
      have hkIndexLt : j.1 - 1 < n - 1 := by omega
      let k : Fin (n - 1) := ⟨j.1 - 1, hkIndexLt⟩
      have hshift :=
        path_edge_of_index_finRotate_eq_path_edge_of_index_refl_succ hn3 (j.1 - 1) hklt
      have honeLe : 1 ≤ j.1 := by omega
      have hsub : j.1 - 1 + 1 = j.1 := Nat.sub_add_cancel honeLe
      have hsuccIndexLt : j.1 - 1 + 1 < n - 1 := by omega
      let succIndex : Fin (n - 1) := ⟨j.1 - 1 + 1, hsuccIndexLt⟩
      have hsucc : succIndex = j := Fin.ext hsub
      refine (is_hamiltonian_path_edge_iff_exists_index (finRotate n) e).2 ⟨k, ?_⟩
      calc
        path_edge_of_index (finRotate n) k =
            path_edge_of_index (Equiv.refl (Fin n)) succIndex := by
                simpa [k, succIndex] using hshift
        _ = path_edge_of_index (Equiv.refl (Fin n)) j := by rw [hsucc]
        _ = e := hj

/-- The first cut of the fixed
Hamiltonian cycle exchanges the reference edge for the wraparound edge. -/
private theorem hamiltonian_path_incidence_vector_finRotate_sub_refl {n : ℕ}
    (hn3 : 3 ≤ n) (hn2 : 2 ≤ n) :
    hamiltonian_path_incidence_vector (finRotate n) -
        hamiltonian_path_incidence_vector (Equiv.refl (Fin n)) =
      Pi.basisFun ℝ (complete_graph_edges n) (standard_last_edge n hn3) -
        Pi.basisFun ℝ (complete_graph_edges n) (reference_edge n hn2) := by
  have hzeroIndexLt : 0 < n - 1 := by omega
  let zeroIndex : Fin (n - 1) := ⟨0, hzeroIndexLt⟩
  -- Use the finset normal form to identify the unique deleted and inserted coordinates.
  have hfinset := hamiltonian_path_edge_finset_finRotate_eq hn3 hn2
  have hrefmem :
      reference_edge n hn2 ∈ hamiltonian_path_edge_finset (Equiv.refl (Fin n)) := by
    have hzeroEdge :
        path_edge_of_index (Equiv.refl (Fin n)) zeroIndex = reference_edge n hn2 := by
      simpa [zeroIndex] using path_edge_of_index_refl_zero_eq_reference_edge hn2
    exact (is_hamiltonian_path_edge_iff_exists_index
      (Equiv.refl (Fin n)) (reference_edge n hn2)).2
        ⟨zeroIndex, hzeroEdge⟩
  have hlastne : standard_last_edge n hn3 ≠ reference_edge n hn2 := by
    intro h
    have hzeroLt : 0 < n := by omega
    have honeLt : 1 < n := by omega
    have hlastLt : n - 1 < n := by omega
    let zero : Fin n := ⟨0, hzeroLt⟩
    let one : Fin n := ⟨1, honeLt⟩
    let last : Fin n := ⟨n - 1, hlastLt⟩
    have hval :
        s(zero, last) = s(zero, one) := by
      simpa [standard_last_edge, reference_edge, zero, last, one] using congrArg Subtype.val h
    rw [Sym2.eq_iff] at hval
    rcases hval with hstraight | hswapped
    · have hend := congrArg Fin.val hstraight.2
      simp [last, one] at hend
      omega
    · have hzero := congrArg Fin.val hswapped.1
      norm_num [zero, one] at hzero
  have hlastnotmem :
      standard_last_edge n hn3 ∉ hamiltonian_path_edge_finset (Equiv.refl (Fin n)) := by
    intro hlastmem
    have hlastErase :
        standard_last_edge n hn3 ∈
          (hamiltonian_path_edge_finset (Equiv.refl (Fin n))).erase
            (reference_edge n hn2) :=
      Finset.mem_erase.2 ⟨hlastne, hlastmem⟩
    have hcards := congrArg Finset.card hfinset
    rw [hamiltonian_path_edge_finset_card,
      Finset.card_insert_of_mem hlastErase,
      Finset.card_erase_of_mem hrefmem,
      hamiltonian_path_edge_finset_card] at hcards
    omega
  -- Each coordinate is now a direct four-way membership calculation.
  ext d
  have hrefne : reference_edge n hn2 ≠ standard_last_edge n hn3 := hlastne.symm
  by_cases hdlast : d = standard_last_edge n hn3
  · subst d
    simp [hamiltonian_path_incidence_vector, hfinset, hlastnotmem, hlastne,
      Pi.basisFun_apply]
  · by_cases hdref : d = reference_edge n hn2
    · subst d
      simp [hamiltonian_path_incidence_vector, hfinset, hrefne, hrefmem,
        Pi.basisFun_apply]
    · by_cases hdmem : d ∈ hamiltonian_path_edge_finset (Equiv.refl (Fin n))
      · simp [hamiltonian_path_incidence_vector, hfinset, hdlast, hdref, hdmem,
          Pi.basisFun_apply]
      · simp [hamiltonian_path_incidence_vector, hfinset, hdlast, hdref, hdmem,
          Pi.basisFun_apply]

/-- The second cut of the fixed
Hamiltonian cycle exchanges the reference edge for `{1, 2}`. -/
private theorem hamiltonian_path_incidence_vector_finRotate_sub_square {n : ℕ}
    (hn3 : 3 ≤ n) (hn2 : 2 ≤ n) :
    hamiltonian_path_incidence_vector (finRotate n) -
        hamiltonian_path_incidence_vector ((finRotate n).trans (finRotate n)) =
      Pi.basisFun ℝ (complete_graph_edges n) (standard_one_two_edge n hn3) -
        Pi.basisFun ℝ (complete_graph_edges n) (reference_edge n hn2) := by
  -- Transport the first cut around the cycle, then reverse the transported difference.
  have hbase := hamiltonian_path_incidence_vector_finRotate_sub_refl hn3 hn2
  have htransport := transport_incidence_difference (finRotate n) hbase
  rw [relabel_standard_last_edge_by_finRotate hn3,
    relabel_reference_edge_by_finRotate hn3] at htransport
  simp only [Equiv.refl_trans] at htransport
  ext d
  have hcoord := congrArg (fun f : complete_graph_edges n → ℝ ↦ f d) htransport
  simp only [Pi.sub_apply] at hcoord ⊢
  linarith

/-- The third cut of the fixed
Hamiltonian cycle exchanges the reference edge for `{2, 3}`. -/
private theorem hamiltonian_path_incidence_vector_finRotate_sub_cube {n : ℕ}
    (hn4 : 4 ≤ n) (hn2 : 2 ≤ n) :
    hamiltonian_path_incidence_vector (finRotate n) -
        hamiltonian_path_incidence_vector
          (((finRotate n).trans (finRotate n)).trans (finRotate n)) =
      Pi.basisFun ℝ (complete_graph_edges n) (standard_two_three_edge n hn4) -
        Pi.basisFun ℝ (complete_graph_edges n) (reference_edge n hn2) := by
  -- Add the `{1,2}` cut to its one-step transport so the intermediate basis coordinate cancels.
  have hn3 : 3 ≤ n := by omega
  have hsquare := hamiltonian_path_incidence_vector_finRotate_sub_square hn3 hn2
  have htransport := transport_incidence_difference (finRotate n) hsquare
  rw [relabel_standard_one_two_edge_by_finRotate hn4,
    relabel_reference_edge_by_finRotate hn3] at htransport
  ext d
  have hsquareCoord := congrArg (fun f : complete_graph_edges n → ℝ ↦ f d) hsquare
  have htransportCoord := congrArg (fun f : complete_graph_edges n → ℝ ↦ f d) htransport
  simp only [Pi.sub_apply] at hsquareCoord htransportCoord ⊢
  linarith

/-- Two Hamiltonian-path vertices coming from one common Hamiltonian tour
can realize the required basis difference against the reference edge. -/
theorem reference_edge_difference_vertex_witness
    (n : ℕ) (hn : 2 ≤ n) (e : complete_graph_edges n) :
    ∃ σ τ : Equiv.Perm (Fin n),
      hamiltonian_path_incidence_vector σ - hamiltonian_path_incidence_vector τ =
        Pi.basisFun ℝ (complete_graph_edges n) e -
          Pi.basisFun ℝ (complete_graph_edges n) (reference_edge n hn) := by
  by_cases href : e = reference_edge n hn
  · -- If the target edge already is the reference edge, one path vertex used twice gives zero.
    refine ⟨Equiv.refl (Fin n), Equiv.refl (Fin n), ?_⟩
    simp [href]
  · -- The three fixed-cycle identities above reduce the problem to relabeling one standard edge
    -- while fixing the two endpoints of the reference edge.
    have hcases := nonreference_edge_cases n hn e href
    rcases hcases with hzero | hone | hdisjoint
    · rcases hzero with ⟨v, hvone, he⟩
      -- An edge `{0,v}` is obtained from the wraparound edge by swapping `last` with `v`.
      have hzeroLt : 0 < n := by omega
      have honeLt : 1 < n := by omega
      let zero : Fin n := ⟨0, hzeroLt⟩
      let one : Fin n := ⟨1, honeLt⟩
      have hvzero : v ≠ zero := by
        intro hv
        apply e.2
        rw [he, hv, Sym2.mk_isDiag_iff]
      have hvzeroVal : v.1 ≠ 0 := by
        intro hv
        apply hvzero
        exact Fin.ext hv
      have hvoneVal : v.1 ≠ 1 := by
        intro hv
        apply hvone
        exact Fin.ext hv
      have hn3 : 3 ≤ n := by
        have hvlt := v.2
        omega
      have hlastLt : n - 1 < n := by omega
      let last : Fin n := ⟨n - 1, hlastLt⟩
      have hzeroLast : zero ≠ last := by
        intro h
        have hval := congrArg Fin.val h
        simp [zero, last] at hval
        omega
      have honeLast : one ≠ last := by
        intro h
        have hval := congrArg Fin.val h
        simp [one, last] at hval
        omega
      let π : Equiv.Perm (Fin n) := Equiv.swap last v
      have hπzero : π zero = zero := by
        exact Equiv.swap_apply_of_ne_of_ne hzeroLast hvzero.symm
      have hπone : π one = one := by
        exact Equiv.swap_apply_of_ne_of_ne honeLast hvone.symm
      have hπlast : π last = v := by
        exact Equiv.swap_apply_left last v
      have hrelabelEdge : relabel_edge π (standard_last_edge n hn3) = e := by
        apply Subtype.ext
        calc
          (relabel_edge π (standard_last_edge n hn3)).1 = s(π zero, π last) := by
            simp [relabel_edge, standard_last_edge, zero, last, Sym2.map_mk]
          _ = s(zero, v) := by rw [hπzero, hπlast]
          _ = e.1 := by simpa [zero] using he.symm
      have hrelabelReference :
          relabel_edge π (reference_edge n hn) = reference_edge n hn := by
        apply relabel_reference_edge_of_fixes_zero_one hn π
        · simpa [zero] using hπzero
        · simpa [one] using hπone
      have hstandard := hamiltonian_path_incidence_vector_finRotate_sub_refl hn3 hn
      have htransport := transport_incidence_difference π hstandard
      rw [hrelabelEdge, hrelabelReference] at htransport
      exact ⟨(finRotate n).trans π, (Equiv.refl (Fin n)).trans π, htransport⟩
    · rcases hone with ⟨v, hvzero, he⟩
      -- An edge `{1,v}` is obtained from `{1,2}` by swapping `2` with `v`.
      have hzeroLt : 0 < n := by omega
      have honeLt : 1 < n := by omega
      let zero : Fin n := ⟨0, hzeroLt⟩
      let one : Fin n := ⟨1, honeLt⟩
      have hvone : v ≠ one := by
        intro hv
        apply e.2
        rw [he, hv, Sym2.mk_isDiag_iff]
      have hvzeroVal : v.1 ≠ 0 := by
        intro hv
        apply hvzero
        exact Fin.ext hv
      have hvoneVal : v.1 ≠ 1 := by
        intro hv
        apply hvone
        exact Fin.ext hv
      have hn3 : 3 ≤ n := by
        have hvlt := v.2
        omega
      have htwoLt : 2 < n := by omega
      let two : Fin n := ⟨2, htwoLt⟩
      have hzeroTwo : zero ≠ two := by
        intro h
        have hval := congrArg Fin.val h
        norm_num [zero, two] at hval
      have honeTwo : one ≠ two := by
        intro h
        have hval := congrArg Fin.val h
        norm_num [one, two] at hval
      let π : Equiv.Perm (Fin n) := Equiv.swap two v
      have hπzero : π zero = zero := by
        exact Equiv.swap_apply_of_ne_of_ne hzeroTwo hvzero.symm
      have hπone : π one = one := by
        exact Equiv.swap_apply_of_ne_of_ne honeTwo hvone.symm
      have hπtwo : π two = v := by
        exact Equiv.swap_apply_left two v
      have hrelabelEdge : relabel_edge π (standard_one_two_edge n hn3) = e := by
        apply Subtype.ext
        calc
          (relabel_edge π (standard_one_two_edge n hn3)).1 = s(π one, π two) := by
            simp [relabel_edge, standard_one_two_edge, one, two, Sym2.map_mk]
          _ = s(one, v) := by rw [hπone, hπtwo]
          _ = e.1 := by simpa [one] using he.symm
      have hrelabelReference :
          relabel_edge π (reference_edge n hn) = reference_edge n hn := by
        apply relabel_reference_edge_of_fixes_zero_one hn π
        · simpa [zero] using hπzero
        · simpa [one] using hπone
      have hstandard := hamiltonian_path_incidence_vector_finRotate_sub_square hn3 hn
      have htransport := transport_incidence_difference π hstandard
      rw [hrelabelEdge, hrelabelReference] at htransport
      exact ⟨finRotate n |>.trans π,
        ((finRotate n).trans (finRotate n)).trans π, htransport⟩
    · rcases hdisjoint with ⟨u, v, huzero, huone, hvzero, hvone, he⟩
      -- Four distinct endpoints give a partial bijection that extends to a vertex permutation.
      have huv : u ≠ v := by
        intro huv
        apply e.2
        rw [he, huv, Sym2.mk_isDiag_iff]
      have huzeroVal : u.1 ≠ 0 := by
        intro hu
        apply huzero
        exact Fin.ext hu
      have huoneVal : u.1 ≠ 1 := by
        intro hu
        apply huone
        exact Fin.ext hu
      have hvzeroVal : v.1 ≠ 0 := by
        intro hv
        apply hvzero
        exact Fin.ext hv
      have hvoneVal : v.1 ≠ 1 := by
        intro hv
        apply hvone
        exact Fin.ext hv
      have huvVal : u.1 ≠ v.1 := by
        intro huv'
        apply huv
        exact Fin.ext huv'
      have hn4 : 4 ≤ n := by
        have hult := u.2
        have hvlt := v.2
        omega
      have hn3 : 3 ≤ n := by omega
      have hzeroLt : 0 < n := by omega
      have honeLt : 1 < n := by omega
      let zero : Fin n := ⟨0, hzeroLt⟩
      let one : Fin n := ⟨1, honeLt⟩
      let source : Fin 4 → Fin n := Fin.castLE hn4
      let target : Fin 4 → Fin n := ![zero, one, u, v]
      have hsource : Function.Injective source := by
        exact Fin.castLE_injective hn4
      have hzeroV : zero ≠ v := by
        intro h
        exact hvzeroVal (congrArg Fin.val h).symm
      have hzeroU : zero ≠ u := by
        intro h
        exact huzeroVal (congrArg Fin.val h).symm
      have honeV : one ≠ v := by
        intro h
        exact hvoneVal (congrArg Fin.val h).symm
      have honeU : one ≠ u := by
        intro h
        exact huoneVal (congrArg Fin.val h).symm
      have htarget : Function.Injective target := by
        -- Checking the four possible indices directly avoids unfolding the vector range API.
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [target, zero, one]
      obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair source target hsource htarget
      have hπzero : π zero = zero := by
        have hs : source (0 : Fin 4) = zero := rfl
        have ht : target (0 : Fin 4) = zero := rfl
        simpa only [hs, ht] using hπ (0 : Fin 4)
      have hπone : π one = one := by
        have hs : source (1 : Fin 4) = one := rfl
        have ht : target (1 : Fin 4) = one := rfl
        simpa only [hs, ht] using hπ (1 : Fin 4)
      have htwoLt : 2 < n := by omega
      let two : Fin n := ⟨2, htwoLt⟩
      have hπtwo : π two = u := by
        have hs : source (2 : Fin 4) = two := rfl
        have ht : target (2 : Fin 4) = u := rfl
        simpa only [hs, ht] using hπ (2 : Fin 4)
      have hthreeLt : 3 < n := by omega
      let three : Fin n := ⟨3, hthreeLt⟩
      have hπthree : π three = v := by
        have hs : source (3 : Fin 4) = three := rfl
        have ht : target (3 : Fin 4) = v := rfl
        simpa only [hs, ht] using hπ (3 : Fin 4)
      have hrelabelEdge : relabel_edge π (standard_two_three_edge n hn4) = e := by
        apply Subtype.ext
        calc
          (relabel_edge π (standard_two_three_edge n hn4)).1 = s(π two, π three) := by
            simp [relabel_edge, standard_two_three_edge, two, three, Sym2.map_mk]
          _ = s(u, v) := by rw [hπtwo, hπthree]
          _ = e.1 := he.symm
      have hrelabelReference :
          relabel_edge π (reference_edge n hn) = reference_edge n hn := by
        apply relabel_reference_edge_of_fixes_zero_one hn π
        · simpa [zero] using hπzero
        · simpa [one] using hπone
      have hstandard := hamiltonian_path_incidence_vector_finRotate_sub_cube hn4 hn
      have htransport := transport_incidence_difference π hstandard
      rw [hrelabelEdge, hrelabelReference] at htransport
      exact ⟨(finRotate n).trans π,
        (((finRotate n).trans (finRotate n)).trans (finRotate n)).trans π, htransport⟩

/-- Every standard basis difference against the reference edge lies in the
direction of the affine span of the Hamiltonian-path polytope. -/
private theorem reference_edge_difference_mem_hamiltonian_path_direction
    (n : ℕ) (hn : 2 ≤ n) (e : complete_graph_edges n) :
    Pi.basisFun ℝ (complete_graph_edges n) e -
        Pi.basisFun ℝ (complete_graph_edges n) (reference_edge n hn) ∈
      (affineSpan ℝ (hamiltonian_path_polytope n)).direction := by
  rcases reference_edge_difference_vertex_witness n hn e with ⟨σ, τ, hdiff⟩
  have hσ_mem : hamiltonian_path_incidence_vector σ ∈ hamiltonian_path_polytope n := by
    -- Each permutation-induced path vector is one generator of the defining convex hull.
    rw [hamiltonian_path_polytope_eq_convexHull]
    exact subset_convexHull ℝ _ (Set.mem_range_self σ)
  have hτ_mem : hamiltonian_path_incidence_vector τ ∈ hamiltonian_path_polytope n := by
    -- The second witness vector belongs to the same generating family.
    rw [hamiltonian_path_polytope_eq_convexHull]
    exact subset_convexHull ℝ _ (Set.mem_range_self τ)
  have hσ_aff :
      hamiltonian_path_incidence_vector σ ∈ affineSpan ℝ (hamiltonian_path_polytope n) := by
    -- Passing from the polytope to its affine span is immediate.
    exact subset_affineSpan ℝ _ hσ_mem
  have hτ_aff :
      hamiltonian_path_incidence_vector τ ∈ affineSpan ℝ (hamiltonian_path_polytope n) := by
    -- The same affine-span inclusion applies to the second vertex.
    exact subset_affineSpan ℝ _ hτ_mem
  have hvsub :
      hamiltonian_path_incidence_vector σ - hamiltonian_path_incidence_vector τ ∈
        (affineSpan ℝ (hamiltonian_path_polytope n)).direction := by
    -- Differences of two affine-span points lie in the direction subspace.
    simpa using AffineSubspace.vsub_mem_direction hσ_aff hτ_aff
  simpa [hdiff] using hvsub

/-- Once the basis differences are in the direction, the whole
coordinate-sum kernel is in the direction by the standard spanning argument. -/
theorem sumCoords_ker_le_hamiltonian_path_direction
    (n : ℕ) (hn : 2 ≤ n) :
    LinearMap.ker (Pi.basisFun ℝ (complete_graph_edges n)).sumCoords ≤
      (affineSpan ℝ (hamiltonian_path_polytope n)).direction := by
  -- Rewrite the zero-sum hyperplane as the span of the reference-edge basis differences.
  rw [sum_zero_submodule_eq_span_reference_differences
    (ι := complete_graph_edges n) (i₀ := reference_edge n hn)]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, rfl⟩
  -- Each generator belongs to the direction by the affine-span difference lemma above.
  exact reference_edge_difference_mem_hamiltonian_path_direction n hn e

/-- The affine dimension of the Hamiltonian-path polytope on `n` vertices is
`Nat.choose n 2 - 1`, with subtraction in `ℕ`. -/
theorem hamiltonian_path_polytope_finrank_direction_affineSpan (n : ℕ) :
    Module.finrank ℝ (affineSpan ℝ (hamiltonian_path_polytope n)).direction =
      Nat.choose n 2 - 1 := by
  by_cases hn : 2 ≤ n
  · have hdirection :
        (affineSpan ℝ (hamiltonian_path_polytope n)).direction =
          LinearMap.ker (Pi.basisFun ℝ (complete_graph_edges n)).sumCoords := by
      -- The upper hyperplane containment and the lower spanning argument meet exactly.
      exact le_antisymm
        (hamiltonian_path_polytope_direction_le_sumCoords_ker n)
        (sumCoords_ker_le_hamiltonian_path_direction n hn)
    -- After identifying the direction with the zero-sum hyperplane, compute its finrank.
    rw [hdirection, @coordinate_sum_ker_finrank (complete_graph_edges n)
      inferInstance ⟨reference_edge n hn⟩]
    rw [card_complete_graph_edges]
  · interval_cases n
    · have hcard : Fintype.card (complete_graph_edges 0) = 0 := by
        rw [card_complete_graph_edges]
        simp
      have hEmpty : IsEmpty (complete_graph_edges 0) := Fintype.card_eq_zero_iff.mp hcard
      have hdirection :
          (affineSpan ℝ (hamiltonian_path_polytope 0)).direction = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 ?_
        intro x _
        ext e
        exact (hEmpty.false e).elim
      rw [hdirection, finrank_bot]
      simp
    · have hcard : Fintype.card (complete_graph_edges 1) = 0 := by
        rw [card_complete_graph_edges]
        simp
      have hEmpty : IsEmpty (complete_graph_edges 1) := Fintype.card_eq_zero_iff.mp hcard
      have hdirection :
          (affineSpan ℝ (hamiltonian_path_polytope 1)).direction = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 ?_
        intro x _
        ext e
        exact (hEmpty.false e).elim
      rw [hdirection, finrank_bot]
      simp

/-- For `m ≥ 2`, the affine hull of the Hamiltonian-path polytope is the
constant-sum affine slice `∑ e, x e = m - 1`. -/
theorem affineSpan_hamiltonianPathPolytope_eq_constantSumSlice
    (m : ℕ) (hm : 2 ≤ m) :
    (affineSpan ℝ (hamiltonian_path_polytope m) : Set (complete_graph_edges m → ℝ)) =
      {x | ∑ e, x e = ((m - 1 : ℕ) : ℝ)} := by
  classical
  let sumCoords : (complete_graph_edges m → ℝ) →ₗ[ℝ] ℝ :=
    (Pi.basisFun ℝ (complete_graph_edges m)).sumCoords
  let x₀ : complete_graph_edges m → ℝ :=
    hamiltonian_path_incidence_vector (Equiv.refl (Fin m))
  let H : AffineSubspace ℝ (complete_graph_edges m → ℝ) :=
    AffineSubspace.mk' x₀ (LinearMap.ker sumCoords)
  have hx₀_mem_poly : x₀ ∈ hamiltonian_path_polytope m := by
    -- The identity permutation contributes one generating vertex of the Hamiltonian-path polytope.
    rw [hamiltonian_path_polytope_eq_convexHull]
    exact subset_convexHull ℝ _ (Set.mem_range_self (Equiv.refl (Fin m)))
  have hx₀_mem_aff :
      x₀ ∈ affineSpan ℝ (hamiltonian_path_polytope m) := by
    -- Any polytope vertex lies in the affine span of the polytope.
    exact subset_affineSpan ℝ _ hx₀_mem_poly
  have hx₀_mem_H : x₀ ∈ H := by
    -- The chosen base point belongs to the affine slice by construction.
    rw [show H = AffineSubspace.mk' x₀ (LinearMap.ker sumCoords) by rfl]
    rw [AffineSubspace.mem_mk']
    simp
  have hdir_eq :
      (affineSpan ℝ (hamiltonian_path_polytope m)).direction = H.direction := by
    -- The path-polytope direction is the zero-sum hyperplane.
    refine le_antisymm ?_ ?_
    · simpa [H, sumCoords] using
        hamiltonian_path_polytope_direction_le_sumCoords_ker m
    · simpa [H, sumCoords] using
        sumCoords_ker_le_hamiltonian_path_direction m hm
  have hAffEq : affineSpan ℝ (hamiltonian_path_polytope m) = H := by
    -- Equal directions plus one common point determine the affine subspace.
    exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨x₀, hx₀_mem_aff, hx₀_mem_H⟩
  calc
    (affineSpan ℝ (hamiltonian_path_polytope m) : Set (complete_graph_edges m → ℝ)) = H := by
      simpa using congrArg
        (fun A : AffineSubspace ℝ (complete_graph_edges m → ℝ) =>
          (A : Set (complete_graph_edges m → ℝ))) hAffEq
    _ = {x | ∑ e, x e = ((m - 1 : ℕ) : ℝ)} := by
      -- Expanding the affine-slice membership rewrites it to the expected constant-sum equation.
      ext x
      have hx₀_sum : sumCoords x₀ = ((m - 1 : ℕ) : ℝ) := by
        simpa [sumCoords, x₀] using
          hamiltonian_path_incidence_vector_sum m (Equiv.refl (Fin m))
      constructor
      · intro hx
        have hx' : x ∈ H := hx
        rw [show H = AffineSubspace.mk' x₀ (LinearMap.ker sumCoords) by rfl] at hx'
        rw [AffineSubspace.mem_mk'] at hx'
        change sumCoords (x - x₀) = 0 at hx'
        rw [LinearMap.map_sub, hx₀_sum] at hx'
        have hxsum : sumCoords x = ((m - 1 : ℕ) : ℝ) := by
          linarith
        simpa [Set.mem_ofPred_eq, sumCoords] using hxsum
      · intro hx
        change x ∈ H
        rw [show H = AffineSubspace.mk' x₀ (LinearMap.ker sumCoords) by rfl]
        rw [AffineSubspace.mem_mk']
        change sumCoords (x - x₀) = 0
        have hxsum : sumCoords x = ((m - 1 : ℕ) : ℝ) := by
          simpa [Set.mem_ofPred_eq, sumCoords] using hx
        rw [LinearMap.map_sub, hx₀_sum]
        rw [hxsum, sub_self]

namespace HamiltonianPathPolytope

/-- The endpoints of a path edge are its two consecutive tour positions. -/
lemma mem_pathEdgeOfIndex_iff
    {n : ℕ} (v : Fin n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    v ∈ ((path_edge_of_index σ k : complete_graph_edges n) : Sym2 (Fin n)) ↔
      v = σ (leftPosition k) ∨ v = σ (rightPosition k) := by
  -- Expose the two consecutive positions while keeping their bound proofs behind named helpers.
  change
    v ∈ (s(σ (leftPosition k), σ (rightPosition k)) : Sym2 (Fin n)) ↔
      v = σ (leftPosition k) ∨ v = σ (rightPosition k)
  simp [Sym2.mem_iff]

/-- Reversing the position order of a Hamiltonian path preserves its
edge-incidence vector. -/
lemma hamiltonianPathIncidence_reverse
    {n : ℕ} (hn : 2 ≤ n) (ρ : Equiv.Perm (Fin n)) :
    hamiltonian_path_incidence_vector (Fin.revPerm.trans ρ) =
      hamiltonian_path_incidence_vector ρ := by
  have hedge (k : Fin (n - 1)) :
      path_edge_of_index (Fin.revPerm.trans ρ) k.rev = path_edge_of_index ρ k := by
    -- Compare endpoint membership, using the public path-edge interface to avoid unfolding its
    -- private position wrappers.
    apply Subtype.ext
    apply Sym2.ext
    intro v
    rw [mem_pathEdgeOfIndex_iff, mem_pathEdgeOfIndex_iff]
    have hleft :
        (Fin.revPerm.trans ρ) (leftPosition k.rev) =
          ρ (rightPosition k) := by
      apply congrArg ρ
      apply Fin.ext
      simp only [Fin.revPerm_apply, Fin.val_rev,
        leftPosition, rightPosition]
      omega
    have hright :
        (Fin.revPerm.trans ρ) (rightPosition k.rev) =
          ρ (leftPosition k) := by
      apply congrArg ρ
      apply Fin.ext
      simp only [Fin.revPerm_apply, Fin.val_rev,
        leftPosition, rightPosition]
      omega
    rw [hleft, hright]
    tauto
  funext e
  simp only [hamiltonian_path_incidence_vector]
  congr 1
  apply propext
  simp only [hamiltonian_path_edge_finset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.rev, ?_⟩
    -- Normalize the double reversal before composing with the membership witness.
    calc
      path_edge_of_index ρ k.rev =
          path_edge_of_index (Fin.revPerm.trans ρ) k := by
            simpa using (hedge k.rev).symm
      _ = e := hk
  · rintro ⟨k, hk⟩
    refine ⟨k.rev, ?_⟩
    calc
      path_edge_of_index (Fin.revPerm.trans ρ) k.rev =
          path_edge_of_index ρ k := hedge k
      _ = e := hk

end HamiltonianPathPolytope
