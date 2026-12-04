/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Order.Rearrangement
public import Mathlib.Tactic.Linarith

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Generalized diagonal matrices

An `m × n` real matrix is generalized diagonal when every entry outside the
main diagonal vanishes.
-/

open scoped BigOperators Matrix

namespace Matrix

/-- The rectangular matrix with profile `d` on the common diagonal and zero entries elsewhere. -/
@[expose] public def rectangularDiagonal {m n : ℕ} {R : Type*} [Zero R]
    (d : Fin (min m n) → R) : Matrix (Fin m) (Fin n) R :=
  fun i j ↦
    if h : i.1 = j.1 then
      d ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
    else 0

/-- The entry of a rectangular diagonal is the profile at the common coordinate when the row
and column coordinates agree, and zero elsewhere. -/
@[simp] public theorem rectangularDiagonal_apply {m n : ℕ} {R : Type*} [Zero R]
    (d : Fin (min m n) → R) (i : Fin m) (j : Fin n) :
    rectangularDiagonal d i j =
      if h : i.1 = j.1 then
        d ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
      else 0 := rfl

/-- A rectangular matrix is diagonal when entries at unequal row and column coordinates vanish. -/
@[expose] public def IsRectangularDiagonal {m n : ℕ} {R : Type*} [Zero R]
    (D : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ i j, i.1 ≠ j.1 → D i j = 0

/-- A rectangular matrix is diagonal exactly when it is obtained by inserting a profile on the
common diagonal. -/
public theorem isRectangularDiagonal_iff_exists_rectangularDiagonal
    {m n : ℕ} {R : Type*} [Zero R] (D : Matrix (Fin m) (Fin n) R) :
    IsRectangularDiagonal D ↔ ∃ d : Fin (min m n) → R, D = rectangularDiagonal d := by
  constructor
  · intro hD
    let d : Fin (min m n) → R := fun k ↦
      D ⟨k.1, (Nat.lt_min.mp k.2).1⟩ ⟨k.1, (Nat.lt_min.mp k.2).2⟩
    refine ⟨d, Matrix.ext fun i j ↦ ?_⟩
    by_cases h : i.1 = j.1
    · rw [rectangularDiagonal_apply, dif_pos h]
      exact congrArg (D i) (Fin.ext h.symm)
    · rw [rectangularDiagonal_apply, dif_neg h]
      exact hD i j h
  · rintro ⟨d, rfl⟩ i j hij
    rw [rectangularDiagonal_apply, dif_neg hij]

/-- Rectangular diagonal insertion is a real linear map. -/
@[expose] public def rectangularDiagonalLinearMap (m n : ℕ) :
    (Fin (min m n) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun := rectangularDiagonal
  map_add' x y := by
    ext i j
    by_cases h : i.1 = j.1 <;> simp [rectangularDiagonal_apply, h]
  map_smul' t x := by
    ext i j
    by_cases h : i.1 = j.1 <;> simp [rectangularDiagonal_apply, h]

/-- Applying the rectangular diagonal linear map inserts the profile on the common diagonal. -/
@[simp] public theorem rectangularDiagonalLinearMap_apply {m n : ℕ}
    (x : Fin (min m n) → ℝ) :
    rectangularDiagonalLinearMap m n x = rectangularDiagonal x := rfl

/-- The Gram matrix of a real rectangular diagonal is diagonal with squared profile entries
followed by zeros. -/
public theorem rectangularDiagonal_gram {m n : ℕ}
    (x : Fin (min m n) → ℝ) :
    (rectangularDiagonal (m := m) (n := n) x)ᴴ * rectangularDiagonal x =
      Matrix.diagonal
        (fun j : Fin n ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0) := by
  classical
  -- Compute the Gram matrix entrywise by isolating the unique common diagonal term.
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.mul_apply]
    by_cases hi : i.1 < m
    · let ii : Fin m := ⟨i.1, hi⟩
      rw [Fintype.sum_eq_single ii]
      · -- On the diagonal, the surviving term is the square of the corresponding diagonal entry.
        have hmin : i.1 < min m n := Nat.lt_min.mpr ⟨hi, i.2⟩
        rw [Matrix.diagonal_apply, ite_eq_left rfl]
        simpa [hmin, pow_two, rectangularDiagonal, ii]
      · intro k hk
        -- Away from the matching row index, the summand is zero.
        have hk' : k.1 ≠ i.1 := by
          intro hki
          apply hk
          ext
          exact hki
        simp [rectangularDiagonal, hk']
    · have hk' : ∀ k : Fin m, k.1 ≠ i.1 := by
        intro k hki
        exact hi (hki ▸ k.2)
      have hsum :
          (∑ k : Fin m,
              (rectangularDiagonal (m := m) (n := n) x)ᴴ i k * rectangularDiagonal x k i) = 0 := by
        -- If the row index lies past `m`, every entry in the `i`-th column is zero.
        apply Fintype.sum_eq_zero
        intro k
        simp [rectangularDiagonal, hk' k]
      have hmin : ¬ i.1 < min m n := by
        intro h
        exact hi (Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))
      rw [Matrix.diagonal_apply, ite_eq_left rfl]
      simpa [hmin] using hsum
  · rw [Matrix.diagonal_apply]
    have hmul : (((rectangularDiagonal (m := m) (n := n) x)ᴴ * rectangularDiagonal (m := m) (n := n) x) i j) = 0 := by
      rw [Matrix.mul_apply]
      by_cases hi : i.1 < m
      · let ii : Fin m := ⟨i.1, hi⟩
        rw [Fintype.sum_eq_single ii]
        · -- Off the diagonal, the surviving term vanishes because the column indices differ.
          have hij' : ii.1 ≠ j.1 := by
            intro h
            apply hij
            ext
            simpa [ii] using h
          simp [rectangularDiagonal, hij']
        · intro k hk
          have hk' : k.1 ≠ i.1 := by
            intro hki
            apply hk
            ext
            exact hki
          simp [rectangularDiagonal, hk']
      · have hk' : ∀ k : Fin m, k.1 ≠ i.1 := by
          intro k hki
          exact hi (hki ▸ k.2)
        have hsum :
            (∑ k : Fin m,
                (rectangularDiagonal (m := m) (n := n) x)ᴴ i k * rectangularDiagonal x k j) = 0 := by
          -- Again, if the would-be matching row is unavailable, every summand is zero.
          apply Fintype.sum_eq_zero
          intro k
          simp [rectangularDiagonal, hk' k]
        simpa using hsum
    rw [ite_eq_right hij]
    exact hmul

/-- The trace of the Gram matrix of a real rectangular diagonal is the sum of the squares of
the common diagonal entries. -/
public theorem rectangularDiagonal_trace_sum_sq {m n : ℕ}
    (x : Fin (min m n) → ℝ) :
    Matrix.trace ((rectangularDiagonal (m := m) (n := n) x)ᵀ * rectangularDiagonal x) = ∑ i, x i ^ 2 := by
  let f : ℕ → ℝ := fun j ↦ if h : j < min m n then x ⟨j, h⟩ ^ 2 else 0
  have hgram := rectangularDiagonal_gram (m := m) (n := n) x
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hgram
  rw [hgram, Matrix.trace_diagonal]
  have hmin : min m n ≤ n := Nat.min_le_right _ _
  have hhead :
      (∑ j ∈ Finset.range (min m n), f j) = ∑ i : Fin (min m n), x i ^ 2 := by
    have hfin : (∑ i : Fin (min m n), f i) = ∑ i : Fin (min m n), x i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      show f i = x i ^ 2
      dsimp [f]
      rw [if_pos i.2]
    calc
      (∑ j ∈ Finset.range (min m n), f j) = ∑ i : Fin (min m n), f i := by
        exact (Fin.sum_univ_eq_sum_range f (min m n)).symm
      _ = ∑ i : Fin (min m n), x i ^ 2 := hfin
  have htail :
      (∑ j ∈ Finset.Ico (min m n) n, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : ¬ j < min m n := by
      exact not_lt_of_ge (Finset.mem_Ico.mp hj).1
    change (if h : j < min m n then x ⟨j, h⟩ ^ 2 else 0) = 0
    simpa [f] using
      (dif_neg hj' :
        (if h : j < min m n then x ⟨j, h⟩ ^ 2 else 0) = 0)
  calc
    (∑ i : Fin n, if h : i.1 < min m n then x ⟨i.1, h⟩ ^ 2 else 0)
      = ∑ j ∈ Finset.range n, f j := by
          exact Fin.sum_univ_eq_sum_range f n
    _ = (∑ j ∈ Finset.range (min m n), f j) + (∑ j ∈ Finset.Ico (min m n) n, f j) := by
          symm
          exact Finset.sum_range_add_sum_Ico _ hmin
    _ = ∑ i : Fin (min m n), x i ^ 2 := by
          rw [hhead, htail, add_zero]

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

/-- The rectangular diagonal embedding is continuous. -/
public theorem continuous_rectangularDiagonal {m n : ℕ} :
    Continuous (Matrix.rectangularDiagonal : (Fin (min m n) → ℝ) → Matrix (Fin m) (Fin n) ℝ) := by
  -- Each entry of the rectangular diagonal embedding is either a fixed coordinate projection or
  -- the constant zero function.
  refine continuous_matrix fun i j ↦ ?_
  by_cases h : i.1 = j.1
  · have hji : j.1 < min m n := Nat.lt_min.mpr ⟨h.symm ▸ i.2, j.2⟩
    let k : Fin (min m n) := ⟨j.1, hji⟩
    simpa [Matrix.rectangularDiagonal_apply, h] using
      (continuous_apply k : Continuous fun x : Fin (min m n) → ℝ ↦ x k)
  · simpa [Matrix.rectangularDiagonal_apply, h] using
      (continuous_const : Continuous fun _ : Fin (min m n) → ℝ ↦ (0 : ℝ))

/-- Rectangular diagonal insertion preserves affine combinations of two profiles. -/
public theorem rectangularDiagonal_segment {m n : ℕ}
    (x y : Fin (min m n) → ℝ) (t : ℝ) :
    Matrix.rectangularDiagonal (m := m) (n := n) (t • x + (1 - t) • y) =
      t • Matrix.rectangularDiagonal (m := m) (n := n) x +
        (1 - t) • Matrix.rectangularDiagonal (m := m) (n := n) y := by
  simpa only [Matrix.rectangularDiagonalLinearMap_apply] using
    ((Matrix.rectangularDiagonalLinearMap m n).map_add (t • x) ((1 - t) • y)).trans
      (congrArg₂ (· + ·) ((Matrix.rectangularDiagonalLinearMap m n).map_smul t x)
        ((Matrix.rectangularDiagonalLinearMap m n).map_smul (1 - t) y))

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
