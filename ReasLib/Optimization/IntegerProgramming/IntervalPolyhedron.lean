/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Tactic.Linarith

/-!
# Interval polyhedra and total unimodularity

For an integer matrix `A`, an interval polyhedron imposes both lower and upper
bounds on the rows of `A x` and on the coordinates of `x`. Translating by the
coordinate lower bound gives a nonnegative system with row blocks `A`, `-A`,
and the identity.

The interval polyhedron is integral for every choice of integral bounds if and
only if `A` is totally unimodular.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.2.
-/

public section

open ReasLib.Optimization.IntegerProgramming
open scoped BigOperators Matrix Pointwise

section

variable {m n : ℕ}

/-- The polyhedron in `ℝ^n` cut out by the interval system
`c ≤ A x ≤ d` and `l ≤ x ≤ u`, where the matrix and bounds are integral and are coerced to `ℝ`
in the defining inequalities. -/
@[expose] def integer_interval_matrix_polyhedron
    (A : Matrix (Fin m) (Fin n) ℤ) (c d : Fin m → ℤ) (l u : Fin n → ℤ) :
    Set (Fin n → ℝ) :=
  let AReal : Matrix (Fin m) (Fin n) ℝ := A.map (Int.castRingHom ℝ)
  {x | (fun i ↦ (c i : ℝ)) ≤ AReal *ᵥ x ∧
      AReal *ᵥ x ≤ (fun i ↦ (d i : ℝ)) ∧
      (fun j ↦ (l j : ℝ)) ≤ x ∧
      x ≤ (fun j ↦ (u j : ℝ))}

/-- Membership in `integer_interval_matrix_polyhedron A c d l u` is exactly the coordinatewise
system `c ≤ A x ≤ d` together with the box constraints `l ≤ x ≤ u`. -/
theorem mem_integer_interval_matrix_polyhedron_iff
    (A : Matrix (Fin m) (Fin n) ℤ) (c d : Fin m → ℤ) (l u : Fin n → ℤ) (x : Fin n → ℝ) :
    x ∈ integer_interval_matrix_polyhedron A c d l u ↔
      (fun i ↦ (c i : ℝ)) ≤ (A.map (Int.castRingHom ℝ)) *ᵥ x ∧
      (A.map (Int.castRingHom ℝ)) *ᵥ x ≤ (fun i ↦ (d i : ℝ)) ∧
      (fun j ↦ (l j : ℝ)) ≤ x ∧
      x ≤ (fun j ↦ (u j : ℝ)) := by
  -- Unfold the defining set and simplify the local real-cast matrix abbreviation.
  simp [integer_interval_matrix_polyhedron]

/-- The three blocks of the interval reduction matrix are indexed by the
upper bounds, lower bounds, and box constraints. -/
private abbrev interval_reduction_row (m n : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin n

/-- The row index for the interval reduction matrix is reindexed to a
single `Fin` type in block order. -/
private def interval_reduction_row_equiv (m n : ℕ) :
    interval_reduction_row m n ≃ Fin ((m + m) + n) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- The unreindexed matrix encoding the inequalities
`A (x - l) ≤ d - A l`, `-A (x - l) ≤ A l - c`, and `x - l ≤ u - l`. -/
private def interval_reduction_matrix_raw
    (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (interval_reduction_row m n) (Fin n) ℤ :=
  Matrix.fromRows (Matrix.fromRows A (-A)) (1 : Matrix (Fin n) (Fin n) ℤ)

/-- The reindexed matrix used to reduce the interval system to the
nonnegative system. Its row blocks are `A`, `-A`, and the identity, in that order. -/
@[expose] def interval_reduction_matrix
    (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin ((m + m) + n)) (Fin n) ℤ :=
  Matrix.reindex ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
    (Equiv.refl _) (Matrix.fromRows (Matrix.fromRows A (-A)) (1 : Matrix (Fin n) (Fin n) ℤ))

/-- The unreindexed right-hand side corresponding to the translated system
for `y = x - l`. -/
private def interval_reduction_rhs_raw
    (A : Matrix (Fin m) (Fin n) ℤ) (c d : Fin m → ℤ) (l u : Fin n → ℤ) :
    interval_reduction_row m n → ℤ
  | Sum.inl (Sum.inl i) => d i - (A *ᵥ l) i
  | Sum.inl (Sum.inr i) => (A *ᵥ l) i - c i
  | Sum.inr j => u j - l j

/-- The reindexed right-hand side for the reduction matrix. -/
@[expose] def interval_reduction_rhs
    (A : Matrix (Fin m) (Fin n) ℤ) (c d : Fin m → ℤ) (l u : Fin n → ℤ) :
    Fin ((m + m) + n) → ℤ :=
  (fun r => match r with
    | Sum.inl (Sum.inl i) => d i - (A *ᵥ l) i
    | Sum.inl (Sum.inr i) => (A *ᵥ l) i - c i
    | Sum.inr j => u j - l j) ∘
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin n))).trans finSumFinEquiv).symm

private theorem interval_reduction_matrix_eq (A : Matrix (Fin m) (Fin n) ℤ) :
    interval_reduction_matrix A = Matrix.reindex (interval_reduction_row_equiv m n)
      (Equiv.refl _) (interval_reduction_matrix_raw A) := rfl

private theorem interval_reduction_rhs_eq (A : Matrix (Fin m) (Fin n) ℤ)
    (c d : Fin m → ℤ) (l u : Fin n → ℤ) :
    interval_reduction_rhs A c d l u =
      interval_reduction_rhs_raw A c d l u ∘ (interval_reduction_row_equiv m n).symm := rfl

/-- On a raw row of the interval reduction matrix, multiplication by a
vector returns the corresponding `A`, `-A`, or identity block entry. -/
private theorem interval_reduction_matrix_raw_mulVec_apply
    (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℝ) (r : interval_reduction_row m n) :
    (((interval_reduction_matrix_raw A).map (Int.castRingHom ℝ)) *ᵥ y) r =
      (Sum.elim
        (Sum.elim ((A.map (Int.castRingHom ℝ)) *ᵥ y)
          ((-(A.map (Int.castRingHom ℝ))) *ᵥ y))
        y) r := by
  -- Expand the outer and inner `fromRows` multiplications once, then read off the chosen row.
  have hnegMap :
      (-A).map (Int.castRingHom ℝ) = -(A.map (Int.castRingHom ℝ)) := by
    ext i j
    simp
  cases r with
  | inl r =>
      cases r with
      | inl i =>
          simp [interval_reduction_matrix_raw, Matrix.fromRows_map, Matrix.fromRows_mulVec,
            Matrix.neg_mulVec]
      | inr i =>
          simp [interval_reduction_matrix_raw, Matrix.fromRows_map, Matrix.fromRows_mulVec]
          change (((-A).map (Int.castRingHom ℝ)) *ᵥ y) i =
              ((-(A.map (Int.castRingHom ℝ))) *ᵥ y) i
          rw [hnegMap]
  | inr j =>
      simp [interval_reduction_matrix_raw, Matrix.fromRows_map, Matrix.fromRows_mulVec,
        Matrix.neg_mulVec]

/-- After reindexing the interval reduction matrix, multiplication by a
vector simply reads off the three expected blocks. -/
private theorem interval_reduction_matrix_mulVec
    (A : Matrix (Fin m) (Fin n) ℤ) (y : Fin n → ℝ) :
    ((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y =
      (Sum.elim
        (Sum.elim ((A.map (Int.castRingHom ℝ)) *ᵥ y)
          ((-(A.map (Int.castRingHom ℝ))) *ᵥ y))
        y) ∘ (interval_reduction_row_equiv m n).symm := by
  let e := interval_reduction_row_equiv m n
  ext i
  have hreindex :
      (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y) i =
        (((interval_reduction_matrix_raw A).map (Int.castRingHom ℝ)) *ᵥ y) (e.symm i) := by
    -- Reindexing the rows only composes the output vector with the inverse equivalence.
    exact
      congrFun
        (Matrix.submatrix_mulVec_equiv
          ((interval_reduction_matrix_raw A).map (Int.castRingHom ℝ))
          y e.symm (Equiv.refl (Fin n)))
        i
  rw [hreindex, interval_reduction_matrix_raw_mulVec_apply]
  rfl

/-- The interval polyhedron is exactly the translated nonnegative
polyhedron obtained from the reduction matrix. -/
theorem mem_interval_reduction_polyhedron_shift_iff
    (A : Matrix (Fin m) (Fin n) ℤ) (c d : Fin m → ℤ) (l u : Fin n → ℤ) (x : Fin n → ℝ) :
    x ∈ integer_interval_matrix_polyhedron A c d l u ↔
      (fun j ↦ x j - (l j : ℝ)) ∈
        nonnegative_matrix_polyhedron (interval_reduction_matrix A)
          (interval_reduction_rhs A c d l u) := by
  let AReal : Matrix (Fin m) (Fin n) ℝ := A.map (Int.castRingHom ℝ)
  let y : Fin n → ℝ := fun j ↦ x j - (l j : ℝ)
  have hAl :
      AReal *ᵥ (fun j ↦ (l j : ℝ)) = fun i ↦ ((A *ᵥ l) i : ℝ) := by
    -- Cast the integral matrix-vector product once so the remaining inequalities are purely real.
    ext i
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) A l i).symm
  have hAy :
      AReal *ᵥ y = AReal *ᵥ x - fun i ↦ ((A *ᵥ l) i : ℝ) := by
    -- The translated variable is `y = x - l`, so its image under `A` is `Ax - Al`.
    have hmul :
        AReal *ᵥ y = AReal *ᵥ x - AReal *ᵥ (fun j ↦ (l j : ℝ)) := by
      exact Matrix.mulVec_sub AReal x (fun j ↦ (l j : ℝ))
    simpa [hAl] using hmul
  constructor
  · intro hx
    rcases (mem_integer_interval_matrix_polyhedron_iff A c d l u x).1 hx with
      ⟨hc, hd, hl, hu⟩
    refine ⟨?_, ?_⟩
    · intro s
      rcases hrow : (interval_reduction_row_equiv m n).symm s with ((i | i) | j)
      · have hiAy :
            (AReal *ᵥ y) i = (AReal *ᵥ x) i - ((A *ᵥ l) i : ℝ) := by
          simpa [AReal, y] using congrFun hAy i
        have hblock :
            (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
                ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i))) =
              (AReal *ᵥ y) i := by
          rw [interval_reduction_matrix_mulVec]
          simp [AReal]
        have hi :
            (AReal *ᵥ y) i ≤ (d i : ℝ) - ((A *ᵥ l) i : ℝ) := by
          nlinarith [hd i, hiAy]
        have hs : s = (interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i)) := by
          simpa [hrow] using ((interval_reduction_row_equiv m n).apply_symm_apply s).symm
        rw [hs, hblock]
        simpa [interval_reduction_rhs_eq, interval_reduction_rhs_raw, AReal] using hi
      · have hiAy :
            (AReal *ᵥ y) i = (AReal *ᵥ x) i - ((A *ᵥ l) i : ℝ) := by
          simpa [AReal, y] using congrFun hAy i
        have hblock :
            (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
                ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i))) =
              -((AReal *ᵥ y) i) := by
          rw [interval_reduction_matrix_mulVec]
          simp [AReal, Matrix.neg_mulVec]
        have hi :
            -((AReal *ᵥ y) i) ≤ ((A *ᵥ l) i : ℝ) - (c i : ℝ) := by
          nlinarith [hc i, hiAy]
        have hs : s = (interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i)) := by
          simpa [hrow] using ((interval_reduction_row_equiv m n).apply_symm_apply s).symm
        rw [hs, hblock]
        simpa [interval_reduction_rhs_eq, interval_reduction_rhs_raw, AReal, sub_eq_add_neg] using hi
      · have hj : y j ≤ (u j : ℝ) - (l j : ℝ) := by
          dsimp [y]
          nlinarith [hu j]
        have hblock :
            (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
                ((interval_reduction_row_equiv m n) (Sum.inr j)) =
              y j := by
          rw [interval_reduction_matrix_mulVec]
          simp
        have hs : s = (interval_reduction_row_equiv m n) (Sum.inr j) := by
          simpa [hrow] using ((interval_reduction_row_equiv m n).apply_symm_apply s).symm
        rw [hs, hblock]
        simpa [interval_reduction_rhs_eq, interval_reduction_rhs_raw, y] using hj
    · intro j
      exact sub_nonneg.mpr (hl j)
  · rintro ⟨hy, hy_nonneg⟩
    refine (mem_integer_interval_matrix_polyhedron_iff A c d l u x).2 ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi₀ :
          (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
              ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i))) ≤
            ((interval_reduction_rhs A c d l u)
              ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i))) : ℝ) :=
        hy ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i)))
      have hblock :
          (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
              ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i))) =
            -((AReal *ᵥ y) i) := by
        rw [interval_reduction_matrix_mulVec]
        simp [AReal, Matrix.neg_mulVec]
      have hi :
          -((AReal *ᵥ y) i) ≤ ((A *ᵥ l) i : ℝ) - (c i : ℝ) := by
        rw [hblock] at hi₀
        simpa [interval_reduction_rhs_eq, interval_reduction_rhs_raw, AReal, y, sub_eq_add_neg] using
          hi₀
      have hiAy :
          (AReal *ᵥ y) i = (AReal *ᵥ x) i - ((A *ᵥ l) i : ℝ) := by
        simpa [AReal, y] using congrFun hAy i
      nlinarith [hi, hiAy]
    · intro i
      have hi₀ :
          (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
              ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i))) ≤
            ((interval_reduction_rhs A c d l u)
              ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i))) : ℝ) :=
        hy ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i)))
      have hblock :
          (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
              ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i))) =
            (AReal *ᵥ y) i := by
        rw [interval_reduction_matrix_mulVec]
        simp [AReal]
      have hi :
          (AReal *ᵥ y) i ≤ (d i : ℝ) - ((A *ᵥ l) i : ℝ) := by
        rw [hblock] at hi₀
        simpa [interval_reduction_rhs_eq, interval_reduction_rhs_raw, AReal, y] using hi₀
      have hiAy :
          (AReal *ᵥ y) i = (AReal *ᵥ x) i - ((A *ᵥ l) i : ℝ) := by
        simpa [AReal, y] using congrFun hAy i
      nlinarith [hi, hiAy]
    · intro j
      have hj : 0 ≤ y j := hy_nonneg j
      dsimp [y] at hj
      linarith
    · intro j
      have hj₀ :
          (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
              ((interval_reduction_row_equiv m n) (Sum.inr j)) ≤
            ((interval_reduction_rhs A c d l u)
              ((interval_reduction_row_equiv m n) (Sum.inr j)) : ℝ) :=
        hy ((interval_reduction_row_equiv m n) (Sum.inr j))
      have hblock :
          (((interval_reduction_matrix A).map (Int.castRingHom ℝ)) *ᵥ y)
              ((interval_reduction_row_equiv m n) (Sum.inr j)) =
            y j := by
        rw [interval_reduction_matrix_mulVec]
        simp
      have hj :
          y j ≤ (u j : ℝ) - (l j : ℝ) := by
        rw [hblock] at hj₀
        simpa [interval_reduction_rhs_eq, interval_reduction_rhs_raw, y] using hj₀
      dsimp [y] at hj
      linarith

/-- The interval polyhedron is the translate of the reduced nonnegative
polyhedron by the lower-bound vector `l`. -/
private theorem integer_interval_matrix_polyhedron_eq_translate_reduced
    (A : Matrix (Fin m) (Fin n) ℤ) (c d : Fin m → ℤ) (l u : Fin n → ℤ) :
    integer_interval_matrix_polyhedron A c d l u =
      (fun j ↦ (l j : ℝ)) +ᵥ
        nonnegative_matrix_polyhedron (interval_reduction_matrix A)
          (interval_reduction_rhs A c d l u) := by
  ext x
  constructor
  · intro hx
    -- Rewrite membership as `x = l + (x - l)` and use the shift lemma for the reduced system.
    rw [Set.mem_vadd_set]
    refine ⟨fun j ↦ x j - (l j : ℝ), ?_, ?_⟩
    · exact (mem_interval_reduction_polyhedron_shift_iff A c d l u x).1 hx
    · funext j
      simp
  · intro hx
    -- Read a translated point as `l + y`, then cancel the translation inside the shift lemma.
    rw [Set.mem_vadd_set] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' :
        (fun j ↦ (fun j ↦ (l j : ℝ) + y j) j - (l j : ℝ)) ∈
          nonnegative_matrix_polyhedron (interval_reduction_matrix A)
            (interval_reduction_rhs A c d l u) := by
      simpa [Pi.add_apply] using hy
    exact
      (mem_interval_reduction_polyhedron_shift_iff
        A c d l u (fun j ↦ (l j : ℝ) + y j)).2 hy'

/-- With zero lower bounds, the interval system is exactly the reduced
nonnegative system associated to the chosen right-hand side `b`. -/
private theorem interval_reduction_zero_lower_eq_nonnegative
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin ((m + m) + n) → ℤ) :
    integer_interval_matrix_polyhedron A
      (fun i ↦ -b ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i))))
      (fun i ↦ b ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i))))
      (fun _ ↦ 0)
      (fun j ↦ b ((interval_reduction_row_equiv m n) (Sum.inr j))) =
      nonnegative_matrix_polyhedron (interval_reduction_matrix A) b := by
  let c : Fin m → ℤ := fun i ↦ -b ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i)))
  let d : Fin m → ℤ := fun i ↦ b ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i)))
  let u : Fin n → ℤ := fun j ↦ b ((interval_reduction_row_equiv m n) (Sum.inr j))
  have hAzero : A *ᵥ (fun _ ↦ 0) = 0 := by
    -- The zero lower bound removes the translation term from the reduced right-hand side.
    ext i
    simp [Matrix.mulVec]
  have hRhs : interval_reduction_rhs A c d (fun _ ↦ 0) u = b := by
    -- Each reindexed row of the reduced right-hand side is read directly from the chosen `b`.
    ext s
    rcases hrow : (interval_reduction_row_equiv m n).symm s with ((i | i) | j)
    · have hs : s = (interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i)) := by
        simpa [hrow] using ((interval_reduction_row_equiv m n).apply_symm_apply s).symm
      rw [hs]
      simp [interval_reduction_rhs_eq, interval_reduction_rhs_raw, c, d, hAzero]
    · have hs : s = (interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i)) := by
        simpa [hrow] using ((interval_reduction_row_equiv m n).apply_symm_apply s).symm
      rw [hs]
      simp [interval_reduction_rhs_eq, interval_reduction_rhs_raw, c, d, hAzero]
    · have hs : s = (interval_reduction_row_equiv m n) (Sum.inr j) := by
        simpa [hrow] using ((interval_reduction_row_equiv m n).apply_symm_apply s).symm
      rw [hs]
      simp [interval_reduction_rhs_eq, interval_reduction_rhs_raw, u]
  -- With zero translation, the reduced right-hand side is exactly `b`.
  ext x
  simpa [c, d, u, hRhs] using
    (mem_interval_reduction_polyhedron_shift_iff A c d (fun _ ↦ 0) u x)

/-- The interval reduction matrix is totally unimodular exactly when the
original matrix is. -/
theorem interval_reduction_matrix_isTotallyUnimodular_iff
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (interval_reduction_matrix A).IsTotallyUnimodular ↔ A.IsTotallyUnimodular := by
  calc
    (interval_reduction_matrix A).IsTotallyUnimodular
        ↔ (interval_reduction_matrix_raw A).IsTotallyUnimodular := by
          simpa [interval_reduction_matrix_eq] using
            Matrix.reindex_isTotallyUnimodular
              (interval_reduction_matrix_raw A) (interval_reduction_row_equiv m n)
              (Equiv.refl (Fin n))
    _ ↔ (Matrix.fromRows A (-A)).IsTotallyUnimodular := by
      simpa [interval_reduction_matrix_raw] using
        Matrix.fromRows_one_isTotallyUnimodular_iff (Matrix.fromRows A (-A))
    _ ↔ A.IsTotallyUnimodular := Matrix.fromRows_self_neg_isTotallyUnimodular_iff A

/-- Let `A` be an `m × n` integral matrix. The polyhedron
`Q := {x | c ≤ A x ≤ d, l ≤ x ≤ u}` is integral for all integral vectors `c`, `d`, `l`, and `u`
if and only if `A` is totally unimodular. -/
theorem integer_interval_matrix_polyhedron_integral_iff_totally_unimodular
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (∀ c d : Fin m → ℤ, ∀ l u : Fin n → ℤ,
      is_integral (integer_interval_matrix_polyhedron A c d l u)) ↔
      A.IsTotallyUnimodular := by
  constructor
  · intro hInterval
    have hReduced :
        ∀ b : Fin ((m + m) + n) → ℤ,
          is_integral (nonnegative_matrix_polyhedron (interval_reduction_matrix A) b) := by
      intro b
      let c : Fin m → ℤ :=
        fun i ↦ -b ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inr i)))
      let d : Fin m → ℤ :=
        fun i ↦ b ((interval_reduction_row_equiv m n) (Sum.inl (Sum.inl i)))
      let u : Fin n → ℤ :=
        fun j ↦ b ((interval_reduction_row_equiv m n) (Sum.inr j))
      -- Encode the arbitrary reduced right-hand side in the interval bounds.
      simpa [c, d, u, interval_reduction_zero_lower_eq_nonnegative (A := A) (b := b)] using
        hInterval c d (fun _ ↦ 0) u
    have hTU :
        (interval_reduction_matrix A).IsTotallyUnimodular :=
      (nonnegative_matrix_polyhedron_integral_iff_totally_unimodular
        (interval_reduction_matrix A)).1 hReduced
    exact (interval_reduction_matrix_isTotallyUnimodular_iff A).1 hTU
  · intro hA c d l u
    have hReducedTU :
        (interval_reduction_matrix A).IsTotallyUnimodular :=
      (interval_reduction_matrix_isTotallyUnimodular_iff A).2 hA
    have hReducedIntegral :
        is_integral
          (nonnegative_matrix_polyhedron (interval_reduction_matrix A)
            (interval_reduction_rhs A c d l u)) :=
      ((nonnegative_matrix_polyhedron_integral_iff_totally_unimodular
        (interval_reduction_matrix A)).2 hReducedTU) (interval_reduction_rhs A c d l u)
    -- Rewrite the interval system as a translate of the reduced system, then use translation
    -- invariance of integral polyhedra.
    rw [integer_interval_matrix_polyhedron_eq_translate_reduced A c d l u]
    exact (is_integral_translate_iff l _).2 hReducedIntegral

end

end
