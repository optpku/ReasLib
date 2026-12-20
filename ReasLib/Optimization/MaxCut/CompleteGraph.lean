/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CompleteGraphEdges
public import ReasLib.LinearAlgebra.Matrix.RegularSimplexGram
public import ReasLib.Optimization.MaxCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Goemans–Williamson relaxation on complete graphs

For the complete graph on `n ≥ 2` vertices with unit edge weights, the
semidefinite relaxation has optimal value `(n / 2)^2`. The regular-simplex
Gram matrix attains this value. The upper bound follows by evaluating the
positive semidefinite quadratic form of any feasible matrix on the
all-ones vector, which shows that the sum of its entries is nonnegative.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 10.6.
-/

public section

open Matrix
open scoped BigOperators

/-- The sum of all entries of a Goemans-Williamson feasible matrix is nonnegative. -/
theorem goemans_williamson_feasible.sum_entries_nonneg {V : Type*} [Fintype V]
    {X : Matrix V V ℝ} (hX : goemans_williamson_feasible X) :
    0 ≤ ∑ i : V, ∑ j : V, X i j := by
  -- Evaluate the PSD quadratic form on the all-ones vector.
  simpa [dotProduct, Matrix.mulVec] using
    (goemans_williamson_feasible.posSemidef hX).dotProduct_mulVec_nonneg
      (fun _ : V ↦ (1 : ℝ))

namespace SimpleGraph.GoemansWilliamson

noncomputable section

/-- The unit edge-weight function on unordered vertex pairs of the complete graph on `Fin n`. -/
@[expose] def completeGraphUnitWeight (n : ℕ) : Sym2 (Fin n) → ℝ :=
  fun _ ↦ 1

/-- The complete-graph unit edge weight is constantly `1`. -/
@[simp] theorem completeGraphUnitWeight_apply (n : ℕ) (e : Sym2 (Fin n)) :
    completeGraphUnitWeight n e = 1 :=
  rfl

/-- For a real matrix with unit diagonal and a complete graph with unit edge weights, the
Goemans-Williamson objective is one quarter of the double sum of `1 - X i j`. -/
theorem objective_completeGraphUnitWeight_eq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hDiag : ∀ v : Fin n, X v v = 1) :
    goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) (completeGraphUnitWeight n) X =
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (1 - X i j) := by
  let g : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun i j ↦ ((2 : ℝ) - X i j - X j i) / 4, by
      intro i j
      ring⟩
  let s : Finset (Fin n) := Finset.univ
  have hEdges :
      @SimpleGraph.edgeFinset (Fin n) (⊤ : SimpleGraph (Fin n))
        (@SimpleGraph.fintypeEdgeSet (Fin n) (⊤ : SimpleGraph (Fin n)) inferInstance
          (Classical.decRel (⊤ : SimpleGraph (Fin n)).Adj)) =
        (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
  have hTerms :
      (∑ p ∈ s.offDiag, g (Sym2.mk.uncurry p)) =
        (1 / 2 : ℝ) * ∑ p ∈ s.offDiag, (1 - X p.1 p.2) := by
    have hSplit :
        (∑ p ∈ s.offDiag, g (Sym2.mk.uncurry p)) =
          ∑ p ∈ s.offDiag, ((1 / 4 : ℝ) * (1 - X p.1 p.2) +
            (1 / 4 : ℝ) * (1 - X p.2 p.1)) := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      change ((2 : ℝ) - X p.1 p.2 - X p.2 p.1) / 4 = _
      ring
    rw [hSplit, Finset.sum_add_distrib,
      Finset.sum_offDiag_swap s (fun i j ↦ (1 / 4 : ℝ) * (1 - X i j)),
      ← Finset.mul_sum]
    ring
  have hDiagZero : ∑ p ∈ s.diag, (1 - X p.1 p.2) = 0 := by
    refine Finset.sum_eq_zero ?_
    rintro ⟨i, j⟩ hp
    obtain rfl : i = j := (Finset.mem_diag.mp hp).2
    simp [hDiag]
  have hFull : (∑ p ∈ s.offDiag, (1 - X p.1 p.2)) =
      ∑ i : Fin n, ∑ j : Fin n, (1 - X i j) := by
    calc
      _ = ∑ p ∈ s.diag ∪ s.offDiag, (1 - X p.1 p.2) := by
        rw [Finset.sum_union (Finset.disjoint_diag_offDiag s), hDiagZero, zero_add]
      _ = _ := by
        rw [Finset.diag_union_offDiag, Finset.sum_product]
  rw [goemans_williamson_objective_eq_sum, hEdges]
  change (∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, completeGraphUnitWeight n e * g e) = _
  simp only [completeGraphUnitWeight_apply, one_mul]
  rw [SimpleGraph.sum_edgeFinset_top_eq_half_sum_offDiag g]
  change (1 / 2 : ℝ) * (∑ p ∈ s.offDiag, g (Sym2.mk.uncurry p)) = _
  rw [hTerms, hFull]
  ring

/-- For at least two vertices, the regular-simplex Gram matrix is feasible for the
Goemans-Williamson relaxation. -/
theorem regularSimplexGram_feasible {n : ℕ} (hn : 2 ≤ n) :
    goemans_williamson_feasible (regularSimplexGram n) :=
  goemans_williamson_feasible.mk (posSemidef_regularSimplexGram hn) (fun i ↦ by simp)

/-- On the complete graph with unit edge weights and at least two vertices, the
regular-simplex Gram matrix achieves objective value `(n / 2)^2`. -/
theorem objective_regularSimplexGram_eq {n : ℕ} (hn : 2 ≤ n) :
    goemans_williamson_objective (⊤ : SimpleGraph (Fin n)) (completeGraphUnitWeight n)
      (regularSimplexGram n) = ((n : ℝ) / 2) ^ 2 := by
  let s : Finset (Fin n) := Finset.univ
  have hDiagZero : ∑ p ∈ s.diag, (1 - regularSimplexGram n p.1 p.2) = 0 := by
    refine Finset.sum_eq_zero ?_
    rintro ⟨i, j⟩ hp
    obtain rfl : i = j := (Finset.mem_diag.mp hp).2
    simp
  have hOffConst : (∑ p ∈ s.offDiag, (1 - regularSimplexGram n p.1 p.2)) =
      (s.offDiag.card : ℝ) * ((n : ℝ) / (n - 1)) := by
    calc
      _ = ∑ _ ∈ s.offDiag, (n : ℝ) / (n - 1) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        rw [one_sub_regularSimplexGram_apply hn, ite_eq_right (Finset.mem_offDiag.mp hp).2.2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hCard : (s.offDiag.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hCardNat : s.offDiag.card = n * (n - 1) := by
      rw [Finset.offDiag_card]
      change Finset.univ.card * Finset.univ.card - Finset.univ.card = n * (n - 1)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hCardNat, Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hFull : (∑ i : Fin n, ∑ j : Fin n, (1 - regularSimplexGram n i j)) =
      (s.offDiag.card : ℝ) * ((n : ℝ) / (n - 1)) := by
    calc
      _ = ∑ p ∈ s ×ˢ s, (1 - regularSimplexGram n p.1 p.2) := by
        rw [Finset.sum_product]
      _ = _ := by
        rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag s),
          hDiagZero, zero_add, hOffConst]
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [objective_completeGraphUnitWeight_eq (fun i ↦ by simp), hFull, hCard]
  field_simp [hn1]
  ring

/-- For a complete graph on at least two vertices with all edge weights equal to `1`, the
optimal value of the Goemans-Williamson semidefinite relaxation is `(n / 2)^2`. -/
theorem value_completeGraphUnitWeight_eq {n : ℕ} (hn : 2 ≤ n) :
    goemans_williamson_value (⊤ : SimpleGraph (Fin n)) (completeGraphUnitWeight n) =
      ((n : ℝ) / 2) ^ 2 := by
  have hAttained : ((n : ℝ) / 2) ^ 2 ∈
      goemans_williamson_objective_values
        (⊤ : SimpleGraph (Fin n)) (completeGraphUnitWeight n) :=
    (mem_goemans_williamson_objective_values_iff _).2
      ⟨regularSimplexGram n, regularSimplexGram_feasible hn, objective_regularSimplexGram_eq hn⟩
  rw [goemans_williamson_value_eq_sSup]
  refine le_antisymm (csSup_le ⟨_, hAttained⟩ ?_) (le_csSup
    (goemansWilliamsonObjectiveValues_bddAbove _ _) hAttained)
  intro r hr
  rcases (mem_goemans_williamson_objective_values_iff _).1 hr with ⟨X, hX, rfl⟩
  rw [objective_completeGraphUnitWeight_eq (goemans_williamson_feasible.diag_eq_one hX)]
  have hExpand : (∑ i : Fin n, ∑ j : Fin n, (1 - X i j)) =
      (n : ℝ) ^ 2 - ∑ i : Fin n, ∑ j : Fin n, X i j := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, pow_two]
  rw [hExpand]
  nlinarith [goemans_williamson_feasible.sum_entries_nonneg hX]

end

end SimpleGraph.GoemansWilliamson
