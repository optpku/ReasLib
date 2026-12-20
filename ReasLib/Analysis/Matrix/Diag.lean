/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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
    · rw [rectangularDiagonal_apply, dite_eq_left h]
      exact congrArg (D i) (Fin.ext h.symm)
    · rw [rectangularDiagonal_apply, dite_eq_right h]
      exact hD i j h
  · rintro ⟨d, rfl⟩ i j hij
    rw [rectangularDiagonal_apply, dite_eq_right hij]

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

/-- Pairing two rectangular diagonals multiplies matching coordinates and
pads the shorter diagonal by zeros. -/
public theorem rectangularDiagonal_transpose_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    {m n : ℕ} (x y : Fin (min m n) → R) :
    (rectangularDiagonal (m := m) (n := n) x)ᵀ * rectangularDiagonal y =
      diagonal fun j : Fin n => if h : j.val < min m n then x ⟨j, h⟩ * y ⟨j, h⟩ else 0 := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hi : i.val < m
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin m)]
    · by_cases hij : i = j
      · subst j
        simp [rectangularDiagonal_apply, Nat.lt_min.mpr ⟨hi, i.isLt⟩]
      · simp [rectangularDiagonal_apply, hij, Fin.val_ne_of_ne hij]
    · intro k _ hk
      have hki : k.val ≠ i.val := fun he => hk (Fin.ext he)
      simp [rectangularDiagonal_apply, hki]
    · simp
  · have hki (k : Fin m) : k.val ≠ i.val := fun he => hi (he ▸ k.isLt)
    have hn : ¬ i.val < min m n := fun h => hi (Nat.lt_min.mp h).1
    simp [rectangularDiagonal_apply, hki, hn]

/-- Rectangular diagonal insertion preserves the entrywise pairing. -/
public theorem trace_rectangularDiagonal_transpose_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    {m n : ℕ} (x y : Fin (min m n) → R) :
    trace ((rectangularDiagonal (m := m) (n := n) x)ᵀ * rectangularDiagonal y) = x ⬝ᵥ y := by
  rw [rectangularDiagonal_transpose_mul, trace_diagonal, dotProduct]
  symm
  let e := Fin.castLE (Nat.min_le_right m n)
  refine Finset.sum_of_injOn e (fun i _ j _ h => Fin.ext (congrArg (@Fin.val n) h))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro j _ hj
    rw [dite_eq_right]
    exact fun h => hj ⟨⟨j.val, h⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    simp [e, i.isLt]

/-- The Gram matrix of a real rectangular diagonal is diagonal with squared profile entries
followed by zeros. -/
public theorem rectangularDiagonal_gram {m n : ℕ}
    (x : Fin (min m n) → ℝ) :
    (rectangularDiagonal (m := m) (n := n) x)ᴴ * rectangularDiagonal x =
      Matrix.diagonal
        (fun j : Fin n ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, sq] using
    rectangularDiagonal_transpose_mul (m := m) (n := n) x x

/-- The trace of the Gram matrix of a real rectangular diagonal is the sum of the squares of
the common diagonal entries. -/
public theorem rectangularDiagonal_trace_sum_sq {m n : ℕ}
    (x : Fin (min m n) → ℝ) :
    Matrix.trace ((rectangularDiagonal (m := m) (n := n) x)ᵀ * rectangularDiagonal x) = ∑ i, x i ^ 2 := by
  simpa only [dotProduct, sq] using
    trace_rectangularDiagonal_transpose_mul (m := m) (n := n) x x

/-- For a square matrix the rectangular and ordinary diagonality conditions agree. -/
public theorem isRectangularDiagonal_iff_isDiag {n : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin n) (Fin n) R) :
    X.IsRectangularDiagonal ↔ X.IsDiag := by
  unfold IsRectangularDiagonal IsDiag
  constructor
  · exact fun h i j hij => h i j (Fin.val_injective.ne_iff.mpr hij)
  · exact fun h i j hij => h (i := i) (j := j) (Fin.val_injective.ne_iff.mp hij)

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
