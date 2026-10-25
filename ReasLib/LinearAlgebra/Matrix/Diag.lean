/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Order.Rearrangement
public import Mathlib.Tactic.Linarith

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Generalized diagonal matrices

An `m × n` real matrix is generalized diagonal when every entry outside the
main diagonal vanishes.
-/

namespace Matrix

/-- A real `m × n` matrix is generalized diagonal when every entry outside the
main diagonal vanishes. -/
public def IsGeneralizedDiag {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → X i j = 0

/-- A square real matrix is generalized diagonal exactly when it is diagonal,
i.e. its `Matrix.IsDiag` predicate holds. -/
public theorem isGeneralizedDiag_iff_isDiag {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X.IsGeneralizedDiag ↔ X.IsDiag := by
  unfold IsGeneralizedDiag IsDiag
  constructor
  · intro h i j hij
    exact h i j (Fin.val_injective.ne_iff.mpr hij)
  · intro h i j hij
    exact h (i := i) (j := j) (Fin.val_injective.ne_iff.mp hij)

end Matrix

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- A matrix commutes with a real diagonal matrix exactly when its entries
vanish across indices with distinct diagonal values. -/
lemma diagonal_commute_iff_off_block_zero (x : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Commute (diagonal x) A ↔ ∀ i j, x i ≠ x j → A i j = 0 := by
  constructor
  · intro hcomm i j hij
    -- Compare the `(i,j)` entries of the two products to isolate the off-block coefficient.
    have hij_entry : ((diagonal x) * A) i j = (A * diagonal x) i j := by
      exact congrFun (congrFun hcomm.eq i) j
    have hmul : x i * A i j = A i j * x j := by
      simpa [Matrix.mul_apply, Matrix.diagonal] using hij_entry
    have hsub : (x i - x j) * A i j = 0 := by
      linarith
    by_contra hAij
    have hx : x i - x j ≠ 0 := sub_ne_zero.mpr hij
    exact hAij ((mul_eq_zero.mp hsub).resolve_left hx)
  · intro hzero
    -- Entrywise, either the diagonal values agree or the off-block entry is zero.
    ext i j
    by_cases hij : x i = x j
    · simp [Matrix.mul_apply, Matrix.diagonal, hij, mul_comm]
    · have hAij : A i j = 0 := hzero i j hij
      simp [Matrix.mul_apply, Matrix.diagonal, hAij, mul_comm]

/-- A strict `yOrd` prefix projector commutes with any matrix whose
entries vanish across different `yOrd` fibers. -/
lemma strict_cut_prefix_projector_commutes_with_supported_matrix
    (yOrd : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hyOrd_antitone : Antitone yOrd)
    (hSupport : ∀ i j : Fin n, yOrd i ≠ yOrd j → A i j = 0)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    Commute (diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)) A := by
  let e : Fin n → ℝ := fun i => if i ≤ m then (1 : ℝ) else 0
  refine (diagonal_commute_iff_off_block_zero e A).2 ?_
  intro i j hij
  by_cases hi : i ≤ m
  · by_cases hj : j ≤ m
    · simp [e, hi, hj] at hij
    · have hyi_ge : yOrd m ≤ yOrd i := by
        simpa using hyOrd_antitone hi
      have hsucc_le_j : (⟨m.1 + 1, hm⟩ : Fin n) ≤ j := by
        exact Nat.succ_le_of_lt (lt_of_not_ge hj)
      have hyj_le : yOrd j ≤ yOrd ⟨m.1 + 1, hm⟩ := hyOrd_antitone hsucc_le_j
      have hyij : yOrd i ≠ yOrd j := by
        apply ne_of_gt
        exact lt_of_lt_of_le (lt_of_le_of_lt hyj_le hgapY) hyi_ge
      exact hSupport i j hyij
  · by_cases hj : j ≤ m
    · have hyj_ge : yOrd m ≤ yOrd j := by
        simpa using hyOrd_antitone hj
      have hsucc_le_i : (⟨m.1 + 1, hm⟩ : Fin n) ≤ i := by
        exact Nat.succ_le_of_lt (lt_of_not_ge hi)
      have hyi_le : yOrd i ≤ yOrd ⟨m.1 + 1, hm⟩ := hyOrd_antitone hsucc_le_i
      have hyij : yOrd i ≠ yOrd j := by
        apply ne_of_lt
        exact lt_of_le_of_lt hyi_le (lt_of_lt_of_le hgapY hyj_ge)
      exact hSupport i j hyij
    · simp [e, hi, hj] at hij

end

end
