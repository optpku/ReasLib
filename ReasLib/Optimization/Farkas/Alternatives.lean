/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import ReasLib.Optimization.Farkas.Rows

/-!
# Matrix forms of Farkas' lemma

For a finite real matrix, this file gives three theorems of alternatives. A system
`A x ≤ a` with free variables is infeasible exactly when a nonnegative row
multiplier annihilates `A` and has strictly negative pairing with `a`.
For the system `A x = a` with `x ≥ 0`, the certificate pairs positively with
`a` and nonpositively with every column of `A`. Adding nonnegative slack
variables gives the alternative for `A x ≤ a` with `x ≥ 0`.
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-- Multiplying the transpose by a vector gives the linear combination of the matrix rows with
that vector as coefficients. -/
private lemma transpose_mulVec_eq_row_sum
    {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (l : ι → ℝ) :
    A.transpose.mulVec l = ∑ i : ι, l i • A i := by
  rw [mulVec_transpose, vecMul_eq_sum]

/-- Matrix inequality feasibility is equivalent to feasibility of the rowwise dot-product inequalities. -/
private lemma exists_mulVec_le_iff_rowwise
    {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (a : ι → ℝ) :
    (∃ x : κ → ℝ, A.mulVec x ≤ a) ↔
      (∃ x : κ → ℝ, ∀ i : ι, dotProduct (A i) x ≤ a i) := by
  rfl

/-- An annihilating nonnegative transpose multiplier with negative pairing is equivalent to
a nonnegative row combination vanishing at the matrix and strictly negative at the right-hand side. -/
private lemma exists_transpose_certificate_iff_row_sum
    {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (a : ι → ℝ) :
    (∃ l : ι → ℝ, 0 ≤ l ∧ A.transpose.mulVec l = 0 ∧ dotProduct a l < 0) ↔
      (∃ l : ι → ℝ, 0 ≤ l ∧ (∑ i, l i • A i) = 0 ∧ (∑ i, l i * a i) < 0) := by
  constructor
  · rintro ⟨l, hl, htranspose, hdot⟩
    -- Rewrite the matrix equation and scalar pairing into the row-family form.
    refine ⟨l, hl, ?_, ?_⟩
    · simpa [transpose_mulVec_eq_row_sum] using htranspose
    · simpa [dotProduct, mul_comm] using hdot
  · rintro ⟨l, hl, hrows, hsum⟩
    -- The same rewrites convert the row-family certificate back to matrix notation.
    refine ⟨l, hl, ?_, ?_⟩
    · simpa [transpose_mulVec_eq_row_sum] using hrows
    · simpa [dotProduct, mul_comm] using hsum

/-- Given `A ∈ ℝ^{m × n}` and `a ∈ ℝ^m`, exactly one of the following two
systems has a solution: `(P)` `A * x ≤ a`; `(D)` there exists `λ ≥ 0` with
`Aᵀ * λ = 0` and `⟪a, λ⟫ < 0`. -/
theorem farkas_inequality_alternative
    {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (a : ι → ℝ) :
    ((∃ x : κ → ℝ, A.mulVec x ≤ a) ∨
        ∃ l : ι → ℝ, 0 ≤ l ∧ A.transpose.mulVec l = 0 ∧ dotProduct a l < 0) ∧
      ¬((∃ x : κ → ℝ, A.mulVec x ≤ a) ∧
        ∃ l : ι → ℝ, 0 ≤ l ∧ A.transpose.mulVec l = 0 ∧ dotProduct a l < 0) := by
  have hcertificate :
      (¬ ∃ x : κ → ℝ, A.mulVec x ≤ a) ↔
        ∃ l : ι → ℝ, 0 ≤ l ∧ A.transpose.mulVec l = 0 ∧ dotProduct a l < 0 := by
    rw [exists_mulVec_le_iff_rowwise, exists_transpose_certificate_iff_row_sum]
    exact infeasible_iff_exists_nonneg_row_certificate A a
  exact ⟨(Classical.em _).elim Or.inl (fun h => Or.inr (hcertificate.mp h)),
    fun h => hcertificate.mpr h.2 h.1⟩

/-- A matrix-vector product is the linear combination of the matrix columns with the vector
coordinates as coefficients. -/
private lemma mulVec_eq_column_sum
    {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    A.mulVec x = ∑ j : κ, x j • Matrix.transpose A j := by
  rw [← vecMul_transpose, vecMul_eq_sum]

/-- A vector is a nonnegative combination of the columns of a matrix if and only if its
scalar pairing is nonpositive on every solution of the homogeneous transpose inequalities. -/
private lemma exists_nonneg_mulVec_eq_iff_valid_transpose
    {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (a : ι → ℝ) :
    (∃ x : κ → ℝ, 0 ≤ x ∧ A.mulVec x = a) ↔
      is_valid_inequality
        {w : ι → ℝ | A.transpose.mulVec w ≤ 0} a 0 := by
  rw [is_valid_inequality.iff_exists_nonneg_row_combination_zero]
  simp only [mulVec_eq_column_sum]

/-- Failure of nonpositive pairing on the homogeneous transpose system is equivalent to
a solution of that system with strictly positive pairing. -/
private lemma exists_positive_pairing_iff_not_valid_transpose
    {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (a : ι → ℝ) :
    (∃ w : ι → ℝ, A.transpose.mulVec w ≤ 0 ∧ 0 < dotProduct a w) ↔
      ¬ is_valid_inequality
        {w : ι → ℝ | A.transpose.mulVec w ≤ 0} a 0 := by
  rw [is_valid_inequality_iff]
  constructor
  · rintro ⟨w, hw, hpos⟩ hvalid
    exact hpos.not_ge (hvalid hw)
  · intro h
    by_contra hno
    apply h
    intro w hw
    exact le_of_not_gt (fun hpos => hno ⟨w, hw, hpos⟩)

/-- Let `A ∈ ℝ^{m × n}` and `a ∈ ℝ^m`. Exactly one of the following two
systems has a solution: `(P)` there exists `x ≥ 0` with `A * x = a`; `(D)` there exists
`w` with `Aᵀ * w ≤ 0` and `⟪a, w⟫ > 0`. -/
theorem farkas_nonnegative_eq_alternative
    {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (a : ι → ℝ) :
    ((∃ x : κ → ℝ, 0 ≤ x ∧ A.mulVec x = a) ∨
        ∃ w : ι → ℝ, A.transpose.mulVec w ≤ 0 ∧ 0 < dotProduct a w) ∧
      ¬((∃ x : κ → ℝ, 0 ≤ x ∧ A.mulVec x = a) ∧
        ∃ w : ι → ℝ, A.transpose.mulVec w ≤ 0 ∧ 0 < dotProduct a w) := by
  rw [exists_nonneg_mulVec_eq_iff_valid_transpose, exists_positive_pairing_iff_not_valid_transpose]
  exact ⟨Classical.em _, fun h => h.2 h.1⟩

/-- The slack-variable matrix appends an identity block to the columns of the given matrix. -/
private abbrev slackMatrix
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin (n + m)) ℝ :=
  fun i => Fin.addCases (fun j : Fin n => A i j) (fun k : Fin m => if i = k then 1 else 0)

/-- Multiplying the slack-variable matrix by the appended vector of inputs and slacks adds
the slacks to the original matrix product. -/
private lemma slackMatrix_mulVec
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (s : Fin m → ℝ) :
    (slackMatrix A).mulVec (Fin.addCases x s) = A.mulVec x + s := by
  -- Split the sum over `Fin (n + m)` into the original coordinates and the slack block.
  ext i
  calc
    (slackMatrix A).mulVec (Fin.addCases x s) i
        = ∑ j : Fin (n + m),
            slackMatrix A i j * Fin.addCases x s j := by
            simp [Matrix.mulVec, dotProduct]
    _ = (∑ j : Fin n,
            slackMatrix A i (Fin.castAdd m j) *
              Fin.addCases x s (Fin.castAdd m j)) +
          ∑ k : Fin m,
            slackMatrix A i (Fin.natAdd n k) *
              Fin.addCases x s (Fin.natAdd n k) := by
            rw [show (∑ j : Fin (n + m),
                slackMatrix A i j * Fin.addCases x s j) =
                ∑ t : Fin n ⊕ Fin m,
                  slackMatrix A i (finSumFinEquiv t) *
                    Fin.addCases x s (finSumFinEquiv t) by
                  symm
                  exact Fintype.sum_equiv finSumFinEquiv
                    (fun t : Fin n ⊕ Fin m =>
                      slackMatrix A i (finSumFinEquiv t) *
                        Fin.addCases x s (finSumFinEquiv t))
                    (fun j : Fin (n + m) =>
                      slackMatrix A i j * Fin.addCases x s j)
                    (by intro t; rfl)]
            rw [Fintype.sum_sum_type]
            simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    _ = (∑ j : Fin n, A i j * x j) + ∑ k : Fin m, (if i = k then 1 else 0) * s k := by
            simp [slackMatrix, Fin.addCases_left, Fin.addCases_right]
    _ = (∑ j : Fin n, A i j * x j) + s i := by
            simp
    _ = (A.mulVec x + s) i := by
            simp [Matrix.mulVec, dotProduct]

/-- A matrix upper-bound system has a nonnegative solution if and only if the equality
system with the identity slack block has a nonnegative solution. -/
private lemma exists_nonneg_mulVec_le_iff_slack
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
    (∃ x : Fin n → ℝ, 0 ≤ x ∧ A.mulVec x ≤ a) ↔
      ∃ z : Fin (n + m) → ℝ, 0 ≤ z ∧ (slackMatrix A).mulVec z = a := by
  constructor
  · rintro ⟨x, hx_nonneg, hx_le⟩
    -- Add the slack vector `a - A x`, which is nonnegative exactly because `A x ≤ a`.
    refine ⟨Fin.addCases x (a - A.mulVec x), ?_, ?_⟩
    · intro j
      cases j using Fin.addCases with
      | left j =>
          simpa [Pi.zero_apply, Fin.addCases_left] using hx_nonneg j
      | right i =>
          simpa [Pi.zero_apply, Fin.addCases_right, Pi.sub_apply] using
            sub_nonneg.mpr (hx_le i)
    · calc
        (slackMatrix A).mulVec (Fin.addCases x (a - A.mulVec x))
            = A.mulVec x + (a - A.mulVec x) :=
              slackMatrix_mulVec A x (a - A.mulVec x)
        _ = a := by
            ext i
            simp
  · rintro ⟨z, hz_nonneg, hz_eq⟩
    let x : Fin n → ℝ := fun j => z (Fin.castAdd m j)
    let s : Fin m → ℝ := fun i => z (Fin.natAdd n i)
    -- Read the first block of coordinates as `x` and the second block as the slack vector.
    have hz_split : z = Fin.addCases x s := by
      ext j
      cases j using Fin.addCases with
      | left j =>
          simp [x, Fin.addCases_left]
      | right i =>
          simp [s, Fin.addCases_right]
    have hEq : A.mulVec x + s = a := by
      calc
        A.mulVec x + s = (slackMatrix A).mulVec (Fin.addCases x s) := by
          symm
          exact slackMatrix_mulVec A x s
        _ = (slackMatrix A).mulVec z := by
          rw [hz_split]
        _ = a := hz_eq
    refine ⟨x, ?_, ?_⟩
    · -- The first block of the nonnegative augmented vector gives `x ≥ 0`.
      intro j
      exact hz_nonneg (Fin.castAdd m j)
    · -- The second block is a nonnegative slack vector, so `A x ≤ a`.
      intro i
      have hs_nonneg : 0 ≤ s i := hz_nonneg (Fin.natAdd n i)
      have hi : A.mulVec x i + s i = a i := congrArg (fun v => v i) hEq
      rw [← hi]
      exact le_add_of_nonneg_right hs_nonneg

/-- The transpose of the slack-variable matrix sends a multiplier to the original transpose
product followed by the multiplier itself. -/
private lemma slackMatrix_transpose_mulVec
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) :
    (slackMatrix A).transpose.mulVec u =
      Fin.addCases (A.transpose.mulVec u) u := by
  -- Compute the transpose action coordinatewise on the original block and the slack block.
  ext j
  cases j using Fin.addCases with
  | left j =>
      simp [slackMatrix, Matrix.mulVec, dotProduct, Fin.addCases_left]
  | right k =>
      simp [slackMatrix, Matrix.mulVec, dotProduct, Fin.addCases_right]

/-- Negation identifies nonpositive slack-matrix transpose multipliers with positive pairing
with nonnegative multipliers having nonnegative original transpose product and negative pairing. -/
private lemma exists_slack_multiplier_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
    (∃ u : Fin m → ℝ,
        (slackMatrix A).transpose.mulVec u ≤ 0 ∧
          0 < dotProduct a u) ↔
      ∃ w : Fin m → ℝ, 0 ≤ w ∧ 0 ≤ A.transpose.mulVec w ∧ dotProduct a w < 0 := by
  constructor
  · rintro ⟨u, hu_nonpos, hu_dot⟩
    -- Negating the multiplier turns the nonpositive equality-form dual into the target
    -- nonnegative inequality-form dual.
    refine ⟨-u, ?_, ?_, ?_⟩
    · intro i
      have hi :
          (slackMatrix A).transpose.mulVec u (Fin.natAdd n i) ≤ 0 :=
        hu_nonpos (Fin.natAdd n i)
      simpa [slackMatrix_transpose_mulVec, Pi.neg_apply] using
        (neg_nonneg.mpr hi)
    · intro j
      have hj :
          (slackMatrix A).transpose.mulVec u (Fin.castAdd m j) ≤ 0 :=
        hu_nonpos (Fin.castAdd m j)
      simpa [slackMatrix_transpose_mulVec, Matrix.mulVec_neg, Pi.neg_apply] using
        (neg_nonneg.mpr hj)
    · simpa [dotProduct_neg] using (neg_neg_of_pos hu_dot)
  · rintro ⟨w, hw_nonneg, hw_transpose, hw_dot⟩
    -- Reversing the same sign change recovers the dual branch of the equality-form theorem.
    refine ⟨-w, ?_, ?_⟩
    · intro j
      cases j using Fin.addCases with
      | left j =>
          have hj : 0 ≤ A.transpose.mulVec w j := hw_transpose j
          simpa [slackMatrix_transpose_mulVec, Matrix.mulVec_neg,
            Pi.neg_apply, Fin.addCases_left] using (neg_nonpos.mpr hj)
      | right i =>
          have hi : 0 ≤ w i := hw_nonneg i
          simpa [slackMatrix_transpose_mulVec, Pi.neg_apply,
            Fin.addCases_right] using (neg_nonpos.mpr hi)
    · simpa [dotProduct_neg] using (neg_pos.mpr hw_dot)

/-- Let `A ∈ ℝ^{m × n}` and `a ∈ ℝ^m`. Exactly one of the following two
systems has a solution: `(P)` `x ≥ 0` and `A * x ≤ a`; `(D)` `w ≥ 0`,
`Aᵀ * w ≥ 0`, and `⟪a, w⟫ < 0`. -/
theorem farkas_nonnegative_le_alternative
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) :
    ((∃ x : Fin n → ℝ, 0 ≤ x ∧ A.mulVec x ≤ a) ∨
        ∃ w : Fin m → ℝ, 0 ≤ w ∧ 0 ≤ A.transpose.mulVec w ∧ dotProduct a w < 0) ∧
      ¬((∃ x : Fin n → ℝ, 0 ≤ x ∧ A.mulVec x ≤ a) ∧
        ∃ w : Fin m → ℝ, 0 ≤ w ∧ 0 ≤ A.transpose.mulVec w ∧ dotProduct a w < 0) := by
  simpa [exists_nonneg_mulVec_le_iff_slack,
    exists_slack_multiplier_iff] using
    farkas_nonnegative_eq_alternative (slackMatrix A) a

end Matrix
