/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.IncidenceSums
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cut parity in cubic graphs

In a finite cubic graph, the degree sum over a vertex subset counts each
internal edge twice and each cut edge once. Thus an odd vertex subset has an
odd cut. In a bridgeless cubic graph the cut has at least three edges, since
a cut consisting of one edge would make that edge a bridge.

The global degree sum also gives `2 |E| = 3 |V|`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 4.
-/

public section

open scoped BigOperators Classical

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a cubic graph, every odd vertex subset has an odd cut. -/
lemma odd_cut_card_of_odd_of_cubic (hcubic : G.IsRegularOfDegree 3) (S : Set V) :
    Odd S.ncard → Odd (G.cutEdgeFinset S).card := by
  intro hOddS
  rw [Set.ncard_eq_toFinset_card'] at hOddS
  have hDegreeSum :
      Finset.sum S.toFinset (fun v ↦ G.degree v) = 3 * S.toFinset.card := by
    -- Regularity turns the left-hand side into a constant sum over `S`.
    calc
      Finset.sum S.toFinset (fun v ↦ G.degree v)
          = Finset.sum S.toFinset (fun _ : V ↦ 3) := by
              refine Finset.sum_congr rfl ?_
              intro v hv
              rw [hcubic.degree_eq]
      _ = S.toFinset.card * 3 := by simp
      _ = 3 * S.toFinset.card := by rw [Nat.mul_comm]
  have hParity :
      3 * S.toFinset.card = 2 * (G.inducedEdgeCoordFinset S).card + (G.cutEdgeFinset S).card := by
    calc
      3 * S.toFinset.card = Finset.sum S.toFinset (fun v ↦ G.degree v) := by
            symm
            exact hDegreeSum
      _ = 2 * (G.inducedEdgeCoordFinset S).card + (G.cutEdgeFinset S).card :=
            sum_degrees_eq_two_mul_induced_add_cut (G := G) S
  have hOddCard : (G.cutEdgeFinset S).card % 2 = 1 := by
    have hSetOdd : S.toFinset.card % 2 = 1 := Nat.odd_iff.mp hOddS
    omega
  exact Nat.odd_iff.mpr hOddCard

/-- Every odd cut in a bridgeless cubic graph has size at least `3`. -/
lemma odd_cut_card_ge_three_of_bridgeless_cubic
    (hbridgeless : ∀ e : G.edgeSet, ¬ G.IsBridge e.1) (hcubic : G.IsRegularOfDegree 3)
    (S : Set V) : Odd S.ncard → 3 ≤ (G.cutEdgeFinset S).card := by
  intro hoddS
  have hoddCut : Odd (G.cutEdgeFinset S).card :=
    odd_cut_card_of_odd_of_cubic (G := G) hcubic S hoddS
  have hneZero : (G.cutEdgeFinset S).card ≠ 0 := by
    intro hzero
    simpa [hzero] using hoddCut
  have hneOne : (G.cutEdgeFinset S).card ≠ 1 := by
    intro hone
    rcases Finset.card_eq_one.mp hone with ⟨e, he⟩
    exact hbridgeless e (isBridge_of_cutEdgeFinset_eq_singleton (G := G) (S := S) (e := e) he)
  have hcutMod : (G.cutEdgeFinset S).card % 2 = 1 := Nat.odd_iff.mp hoddCut
  have honeLt : 1 < (G.cutEdgeFinset S).card :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hneZero, hneOne⟩
  -- An odd natural number strictly larger than `1` is at least `3`.
  omega

/-- A finite cubic graph satisfies `2 * |E(G)| = 3 * |V|`. -/
lemma two_mul_card_edges_eq_three_mul_card_vertices_of_cubic
    (hcubic : G.IsRegularOfDegree 3) :
    2 * Fintype.card G.edgeSet = 3 * Fintype.card V := by
  -- Global handshaking turns the degree-`3` hypothesis into the standard edge-count identity.
  calc
    2 * Fintype.card G.edgeSet = 2 * G.edgeFinset.card := by
          rw [SimpleGraph.card_edgeSet]
    _ = ∑ v : V, G.degree v := by
          symm
          exact G.sum_degrees_eq_twice_card_edges
    _ = ∑ v : V, 3 := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          rw [hcubic.degree_eq]
    _ = 3 * Fintype.card V := by
          simp [mul_comm]

end SimpleGraph
