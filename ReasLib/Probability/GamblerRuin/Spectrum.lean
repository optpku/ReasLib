/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.GamblerRuin
public import ReasLib.Analysis.SpecialFunctions.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectrum of the gambler's ruin chain

For the walk on `{0, …, N}` with absorbing endpoints and right-step probability
`r`, the real spectrum consists of `1` and the modes `σ cos (kπ / N)` for
`1 ≤ k < N`, where `σ = sqrt (4 * r * (1 - r))`. The nonabsorbing eigenvalues
have modulus at most `σ cos (π / N)`.

The characteristic polynomial comes from the determinant recurrence for the
tridiagonal interior block. Scaled Chebyshev polynomials of the second kind give
the interior factor and its cosine roots.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open scoped BigOperators

noncomputable section

namespace ProbabilityTheory

/-- The scale `σ = sqrt (4 * r * (1 - r))` in the gambler's ruin spectrum, which is the
standard deviation of a step taking values `1` and `-1` with probabilities `r` and `1 - r`
when `0 ≤ r ≤ 1`. -/
@[expose] def gamblerRuinSigma (r : ℝ) : ℝ :=
  Real.sqrt (4 * r * (1 - r))

/-- The cosine modes `σ cos (kπ / N)` of the gambler's ruin transition matrix, indexed by
`k = n + 1` for `n : Fin (N - 1)`. -/
@[expose] def gamblerRuinNontrivialEigenvalue (N : ℕ) (r : ℝ) : Fin (N - 1) → ℝ :=
  fun n ↦ gamblerRuinSigma r * Real.cos ((((n : ℕ) : ℝ) + 1) * Real.pi / N)

/-- The explicit decay rate `σ cos (π / N)`, the largest cosine mode when `2 ≤ N`. -/
@[expose] def gamblerRuinDecayRate (N : ℕ) (r : ℝ) : ℝ :=
  gamblerRuinSigma r * Real.cos (Real.pi / (N : ℝ))

/-- The variance scale `σ` vanishes at the degenerate endpoint
probabilities `r = 0` and `r = 1`. -/
private lemma gamblerRuinSigma_eq_zero_of_eq_zero_or_one {r : ℝ} (hr : r = 0 ∨ r = 1) :
    gamblerRuinSigma r = 0 := by
  -- Proof comment: at both endpoints the radicand `4 * r * (1 - r)` is zero.
  rcases hr with rfl | rfl <;> simp [gamblerRuinSigma]

/-- At the degenerate endpoint probabilities, every nontrivial mode
collapses to the zero eigenvalue. -/
lemma gamblerRuinNontrivialEigenvalue_eq_zero_of_eq_zero_or_one
    (N : ℕ) {r : ℝ} (hr : r = 0 ∨ r = 1) (n : Fin (N - 1)) :
    gamblerRuinNontrivialEigenvalue N r n = 0 := by
  -- Proof comment: the cosine factor stays bounded, so the vanishing prefactor `σ` kills it.
  simp [gamblerRuinNontrivialEigenvalue, gamblerRuinSigma_eq_zero_of_eq_zero_or_one hr]

/-- The `Fin (N - 1)` indexing in `gamblerRuinNontrivialEigenvalue`
matches the interval indexing `k = 1, ..., N - 1` used by the Chebyshev root factorization. -/
lemma gamblerRuinNontrivialEigenvalue_range_iff
    (N : ℕ) (hN : 2 ≤ N) {r x : ℝ} :
    (∃ n : Fin (N - 1), x = gamblerRuinNontrivialEigenvalue N r n) ↔
      ∃ k ∈ Finset.Icc 1 (N - 1),
        x = gamblerRuinSigma r * Real.cos (Real.pi * k / N) := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨(n : ℕ) + 1, ?_, ?_⟩
    · -- Proof comment: `n : Fin (N - 1)` corresponds to `k = n + 1` in the interval indexing.
      rw [Finset.mem_Icc]
      have hn := n.isLt
      omega
    · -- Proof comment: after reindexing, the phase is the same angle written in the textbook form.
      simp [gamblerRuinNontrivialEigenvalue, mul_comm]
  · rintro ⟨k, hk, hxk⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N - 1 := (Finset.mem_Icc.mp hk).2
    let n : Fin (N - 1) := ⟨k - 1, by
      have hNsub := Nat.sub_pos_of_lt hN
      omega⟩
    have hn : (n : ℕ) + 1 = k := by
      dsimp [n]
      omega
    refine ⟨n, ?_⟩
    -- Proof comment: the inverse reindexing `n = k - 1` recovers the original mode formula.
    calc
      x = gamblerRuinSigma r * Real.cos (Real.pi * k / N) := hxk
      _ = gamblerRuinSigma r * Real.cos (Real.pi * ((((n : ℕ) : ℝ) + 1)) / N) := by
        have hnReal : (((n : ℕ) : ℝ) + 1) = k := by
          exact_mod_cast hn
        rw [← hnReal]
      _ = gamblerRuinSigma r * Real.cos ((((n : ℕ) : ℝ) + 1) * Real.pi / N) := by
        congr 1
        rw [mul_comm]
      _ = gamblerRuinNontrivialEigenvalue N r n := by
        rw [gamblerRuinNontrivialEigenvalue]

/-- The diagonal contribution to the endpoint characteristic polynomial
is exactly the two absorbing factors `(X - 1)` and the `N - 1` interior factors `X`. -/
private lemma gamblerRuinTransitionMatrixReal_diagonalProduct
    (N : ℕ) (hN : 2 ≤ N) {r : ℝ} :
    ∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (gamblerRuinTransitionMatrixReal N r i i)) =
      (Polynomial.X - 1) ^ 2 * Polynomial.X ^ (N - 1) := by
  have hN1 : 1 ≤ N := by
    omega
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel hN1
  let f : ℕ → Polynomial ℝ := fun i ↦
    if h : i < N + 1 then
      Polynomial.X - Polynomial.C (gamblerRuinTransitionMatrixReal N r ⟨i, h⟩ ⟨i, h⟩)
    else
      1
  -- Proof comment: split the full diagonal product into the first boundary index, the `N - 1`
  -- interior indices, and the final boundary index.
  rw [Finset.prod_fin_eq_prod_range]
  have hsplit :
      (∏ i ∈ Finset.range (N + 1), f i) =
        ((∏ i ∈ Finset.range (N - 1), f (i + 1)) * f 0) * f N := by
    calc
      (∏ i ∈ Finset.range (N + 1), f i) = (∏ i ∈ Finset.range N, f i) * f N := by
        rw [Finset.prod_range_succ]
      _ = ((∏ i ∈ Finset.range (N - 1), f (i + 1)) * f 0) * f N := by
        rw [show (∏ i ∈ Finset.range N, f i) = (∏ i ∈ Finset.range (N - 1), f (i + 1)) * f 0 by
          simpa [f, hpred] using (Finset.prod_range_succ' f (N - 1))]
  rw [hsplit]
  have hInterior :
      (∏ k ∈ Finset.range (N - 1), f (k + 1)) =
        Polynomial.X ^ (N - 1) := by
    calc
      (∏ k ∈ Finset.range (N - 1), f (k + 1))
          = ∏ k ∈ Finset.range (N - 1), (Polynomial.X : Polynomial ℝ) := by
              refine Finset.prod_congr rfl ?_
              intro k hk
              have hkRange : k < N - 1 := Finset.mem_range.mp hk
              have hklt : k + 1 < N + 1 := by
                omega
              have hi0 : (⟨k + 1, hklt⟩ : Fin (N + 1)) ≠ 0 := by
                simp
              have hiN : (⟨k + 1, hklt⟩ : Fin (N + 1)) ≠ Fin.last N := by
                intro h
                have hval := congrArg Fin.val h
                simp at hval
                omega
              have hdiag :
                  gamblerRuinTransitionMatrixReal N r ⟨k + 1, hklt⟩ ⟨k + 1, hklt⟩ = 0 := by
                simp [gamblerRuinTransitionMatrixReal, hi0, hiN]
              have hf :
                  f (k + 1) =
                    Polynomial.X -
                      Polynomial.C
                        (gamblerRuinTransitionMatrixReal N r ⟨k + 1, hklt⟩ ⟨k + 1, hklt⟩) := by
                have hkN : k < N := by
                  omega
                simp [f, hkN]
              rw [hf, hdiag]
              simp
      _ = Polynomial.X ^ (N - 1) := by
            rw [Finset.prod_const]
            simp
  -- Proof comment: the absorbing boundary states contribute the two `(X - 1)` factors.
  have hFirst : f 0 = Polynomial.X - 1 := by
    simp [f, gamblerRuinTransitionMatrixReal]
  have hLast : f N = Polynomial.X - 1 := by
    have hN0 : N ≠ 0 := by
      omega
    have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := by
      ext
      simp
    simp [f, gamblerRuinTransitionMatrixReal, hN0, hlast]
  rw [hInterior, hFirst, hLast]
  simp [pow_two, mul_comm, mul_left_comm]

/-- At the endpoint probabilities `r = 0` or `r = 1`, the transition
matrix has characteristic polynomial `(X - 1)^2 * X^(N - 1)`. -/
lemma gamblerRuinTransitionMatrixReal_charpoly_eq_endpoint
    (N : ℕ) (hN : 2 ≤ N) {r : ℝ} (hr : r = 0 ∨ r = 1) :
    (gamblerRuinTransitionMatrixReal N r).charpoly =
      (Polynomial.X - 1) ^ 2 * Polynomial.X ^ (N - 1) := by
  rcases hr with rfl | rfl
  · -- Route correction: for `r = 0`, transpose the lower-triangular matrix so the upper-triangular
    -- characteristic-polynomial formula applies without rebuilding a second determinant argument.
    have htri :
        Matrix.BlockTriangular (Matrix.transpose (gamblerRuinTransitionMatrixReal N 0)) id := by
      intro i j hij
      by_cases hj0 : j = 0
      · subst hj0
        have hi0 : i ≠ 0 := by
          exact ne_of_gt hij
        simp [Matrix.transpose, gamblerRuinTransitionMatrixReal, hi0]
      · have hjN : j ≠ Fin.last N := by
          intro h
          have : i ≤ j := by
            simpa [h] using (Fin.le_last i)
          exact (not_lt_of_ge this) hij
        have hijVal : j.1 < i.1 := hij
        have hstep : ¬j.1 = i.1 + 1 := by
          omega
        simp [Matrix.transpose, gamblerRuinTransitionMatrixReal, hj0, hjN, hstep]
    calc
      (gamblerRuinTransitionMatrixReal N 0).charpoly
          = (Matrix.transpose (gamblerRuinTransitionMatrixReal N 0)).charpoly := by
              symm
              exact Matrix.charpoly_transpose (gamblerRuinTransitionMatrixReal N 0)
      _ = ∏ i : Fin (N + 1),
            (Polynomial.X -
              Polynomial.C ((Matrix.transpose (gamblerRuinTransitionMatrixReal N 0)) i i)) := by
            exact Matrix.charpoly_of_isUpperTriangular _ htri
      _ = (Polynomial.X - 1) ^ 2 * Polynomial.X ^ (N - 1) := by
            simpa [Matrix.transpose_apply] using
              (gamblerRuinTransitionMatrixReal_diagonalProduct N hN (r := (0 : ℝ)))
  · -- Proof comment: when `r = 1`, the only off-diagonal entries lie on the superdiagonal, so the
    -- matrix is already upper triangular.
    have htri : (gamblerRuinTransitionMatrixReal N 1).BlockTriangular id := by
      intro i j hij
      have hi0 : i ≠ 0 := by
        intro h
        subst h
        exact (not_lt_of_ge (Fin.zero_le j)) hij
      by_cases hiN : i = Fin.last N
      · have hjN : j ≠ Fin.last N := by
          intro h
          simp [h, hiN] at hij
        have hN0 : N ≠ 0 := by
          omega
        simp [gamblerRuinTransitionMatrixReal, hiN, hjN, hN0]
      · have hijVal : j.1 < i.1 := hij
        have hstep : ¬j.1 = i.1 + 1 := by
          omega
        simp [gamblerRuinTransitionMatrixReal, hi0, hiN, hstep]
    calc
      (gamblerRuinTransitionMatrixReal N 1).charpoly
          = ∏ i : Fin (N + 1),
              (Polynomial.X - Polynomial.C (gamblerRuinTransitionMatrixReal N 1 i i)) := by
                exact Matrix.charpoly_of_isUpperTriangular _ htri
      _ = (Polynomial.X - 1) ^ 2 * Polynomial.X ^ (N - 1) := by
            simpa using gamblerRuinTransitionMatrixReal_diagonalProduct N hN (r := (1 : ℝ))

/-- In the degenerate endpoint cases `r = 0` or `r = 1`, the only
characteristic-polynomial roots are the absorbing root `1` and the collapsed nontrivial root `0`. -/
private lemma gamblerRuinCharpoly_isRoot_iff_endpoint
    (N : ℕ) (hN : 2 ≤ N) {r x : ℝ} (hr : r = 0 ∨ r = 1) :
    Polynomial.IsRoot (gamblerRuinTransitionMatrixReal N r).charpoly x ↔
      x = 1 ∨ ∃ k ∈ Finset.Icc 1 (N - 1),
        x = gamblerRuinSigma r * Real.cos (Real.pi * k / N) := by
  have hchar := gamblerRuinTransitionMatrixReal_charpoly_eq_endpoint N hN hr
  have hNsub : N - 1 ≠ 0 := by
    omega
  have hroot :
      Polynomial.IsRoot (((Polynomial.X - 1) ^ 2 * Polynomial.X ^ (N - 1) : Polynomial ℝ)) x ↔
        x = 1 ∨ x = 0 := by
    -- Proof comment: after evaluating the explicit endpoint polynomial, only the factors
    -- `x - 1` and `x` can vanish.
    simp [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, pow_two, hNsub, mul_eq_zero, sub_eq_zero]
  have hσzero : gamblerRuinSigma r = 0 := gamblerRuinSigma_eq_zero_of_eq_zero_or_one hr
  have hOneMem : 1 ∈ Finset.Icc 1 (N - 1) := by
    simp [Finset.mem_Icc]
    omega
  rw [hchar, hroot]
  constructor
  · intro hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ⟨1, hOneMem, ?_⟩
      simp [hσzero]
  · intro hx
    rcases hx with rfl | ⟨k, hk, hxk⟩
    · exact Or.inl rfl
    · right
      simpa [hσzero] using hxk

/-- The scalar recurrence for the interior tridiagonal determinant, with initial values
`1` and `x` and recurrence coefficients `x` and `-r * (1 - r)`. -/
@[expose] def gamblerRuinCharacteristicValue (r x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 =>
      x * gamblerRuinCharacteristicValue r x (n + 1) -
        r * (1 - r) * gamblerRuinCharacteristicValue r x n

/-- In the strict interior regime `0 < r < 1`, the variance scale
`σ` squares to `4 r (1 - r)`. -/
private lemma gamblerRuinSigma_sq_of_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    gamblerRuinSigma r ^ (2 : ℕ) = 4 * r * (1 - r) := by
  -- Proof comment: the radicand is nonnegative, so `sq_sqrt` identifies `σ²` with it.
  have hradicand : 0 ≤ 4 * r * (1 - r) := by
    nlinarith
  rw [gamblerRuinSigma]
  exact Real.sq_sqrt hradicand

/-- The strict interior regime `0 < r < 1` forces `σ ≠ 0`. -/
private lemma gamblerRuinSigma_ne_zero_of_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    gamblerRuinSigma r ≠ 0 := by
  -- Proof comment: a positive radicand gives a nonzero square root.
  have hradicand : 0 < 4 * r * (1 - r) := by
    nlinarith
  rw [gamblerRuinSigma]
  exact Real.sqrt_ne_zero'.2 hradicand

/-- The scalar recurrence from the interior determinant is solved by the
Chebyshev polynomial `U_n` after the normalization `x / σ`. -/
lemma gamblerRuinCharacteristicValue_eq_chebyshevEval {r x : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    gamblerRuinCharacteristicValue r x n =
      (gamblerRuinSigma r / 2) ^ n *
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (x / gamblerRuinSigma r) := by
  have hσne : gamblerRuinSigma r ≠ 0 := gamblerRuinSigma_ne_zero_of_pos hr0 hr1
  have hσsq : gamblerRuinSigma r ^ (2 : ℕ) = 4 * r * (1 - r) :=
    gamblerRuinSigma_sq_of_pos hr0 hr1
  -- Proof comment: match the characteristic-value recursion with the standard recursion of
  -- `Chebyshev.U` after normalizing by the nonzero scale `σ`.
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [gamblerRuinCharacteristicValue, Polynomial.Chebyshev.U_zero]
  | one =>
      simp [gamblerRuinCharacteristicValue, Polynomial.Chebyshev.U_one]
      field_simp [hσne]
  | more n ih1 ih2 =>
      have hrMul : r * (1 - r) = gamblerRuinSigma r ^ (2 : ℕ) / 4 := by
        linarith [hσsq]
      simp [gamblerRuinCharacteristicValue, ih1, ih2, Polynomial.Chebyshev.U_add_two]
      field_simp [hσne]
      rw [hrMul]
      ring

/-- Rescaling the Chebyshev roots by a nonzero `σ` and reversing the linear factors
gives the product of `σ cos (π k / (n + 1)) - x` with the overall sign `(-1)^n`. -/
private lemma scaledChebyshevRootProduct_eq_gamblerRuinProduct {σ x : ℝ} {n : ℕ} (hσne : σ ≠ 0) :
    (σ / 2) ^ n * (2 : ℝ) ^ n *
        ∏ k ∈ Finset.Icc 1 n, (x / σ - Real.cos (Real.pi * k / (n + 1))) =
      (-1 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, (σ * Real.cos (Real.pi * k / (n + 1)) - x) := by
  have hprod :
      ∏ k ∈ Finset.Icc 1 n, (x / σ - Real.cos (Real.pi * k / (n + 1))) =
        ∏ k ∈ Finset.Icc 1 n, ((-1 / σ) * (σ * Real.cos (Real.pi * k / (n + 1)) - x)) := by
    -- Proof comment: normalize each factor with one field computation.
    refine Finset.prod_congr rfl ?_
    intro k hk
    field_simp [hσne]
    ring
  have hscalar : (σ / 2) ^ n * (2 : ℝ) ^ n * (-1 / σ) ^ n = (-1 : ℝ) ^ n := by
    have hbase : (σ / 2) * 2 * (-1 / σ) = -1 := by
      field_simp [hσne]
    repeat rw [← mul_pow]
    rw [hbase]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : (Finset.Icc 1 n).card = n := by
    simp
  rw [hcard]
  calc
    (σ / 2) ^ n * (2 : ℝ) ^ n *
        (((-1 / σ) ^ n) * ∏ k ∈ Finset.Icc 1 n, (σ * Real.cos (Real.pi * k / (n + 1)) - x)) =
      (((σ / 2) ^ n * (2 : ℝ) ^ n * (-1 / σ) ^ n) *
        ∏ k ∈ Finset.Icc 1 n, (σ * Real.cos (Real.pi * k / (n + 1)) - x)) := by
      ring
    _ = (-1 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, (σ * Real.cos (Real.pi * k / (n + 1)) - x) := by
      rw [hscalar]

/-- After removing the two absorbing boundary states from `x I - P`,
the remaining block is a tridiagonal matrix with diagonal `x`, superdiagonal `-r`,
and subdiagonal `-(1 - r)`. -/
@[expose] def gamblerRuinInteriorMatrix (m : ℕ) (r x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦
    if i = j then
      x
    else if j.1 = i.1 + 1 then
      -r
    else if i.1 = j.1 + 1 then
      -(1 - r)
    else
      0

/-- Deleting the first row and first column of the interior tridiagonal
matrix preserves the same tridiagonal shape one size smaller. -/
private lemma gamblerRuinInteriorMatrix_submatrix_succ_succ
    (n : ℕ) (r x : ℝ) :
    (gamblerRuinInteriorMatrix (n + 2) r x).submatrix Fin.succ Fin.succ =
      gamblerRuinInteriorMatrix (n + 1) r x := by
  -- Proof comment: shifting both indices by one preserves equality and nearest-neighbor relations.
  ext i j
  simp [gamblerRuinInteriorMatrix]

/-- The off-diagonal minor from the first row expansion has a sparse
first column whose only surviving entry is `-(1 - r)`. -/
private lemma gamblerRuinInteriorStepMinor_det_eq
    (n : ℕ) (r x : ℝ) :
    ((gamblerRuinInteriorMatrix (n + 2) r x).submatrix Fin.succ (Fin.succ 0).succAbove).det =
      -(1 - r) * (gamblerRuinInteriorMatrix n r x).det := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (gamblerRuinInteriorMatrix (n + 2) r x).submatrix Fin.succ (Fin.succ 0).succAbove
  have hsub :
      B.submatrix Fin.succ Fin.succ = gamblerRuinInteriorMatrix n r x := by
    -- Proof comment: removing the top row and left column of the sparse minor leaves the same
    -- tridiagonal matrix on the indices `2, ..., n + 1`.
    ext i j
    simp [B, gamblerRuinInteriorMatrix]
  have htail :
      (∑ i : Fin n,
          (-1 : ℝ) ^ (i.succ : ℕ) * B i.succ 0 *
            (B.submatrix i.succ.succAbove Fin.succ).det) = (0 : ℝ) := by
    classical
    show Finset.sum Finset.univ
        (fun i : Fin n ↦
          (-1 : ℝ) ^ (i.succ : ℕ) * B i.succ 0 *
            (B.submatrix i.succ.succAbove Fin.succ).det) = 0
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [show B i.succ 0 = 0 by simp [B, gamblerRuinInteriorMatrix]]
    simp
  -- Proof comment: expand the first column; only the top entry `-(1 - r)` survives.
  rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ, htail]
  rw [show (B.submatrix (Fin.succAbove 0) Fin.succ).det = (gamblerRuinInteriorMatrix n r x).det by
    simpa only [Fin.succAbove_zero] using congrArg Matrix.det hsub]
  simp [B, gamblerRuinInteriorMatrix]

/-- The determinant of the interior tridiagonal matrix equals the scalar characteristic value
at the same size. -/
lemma gamblerRuinInteriorMatrix_det_eq_characteristicValue
    (m : ℕ) (r x : ℝ) :
    (gamblerRuinInteriorMatrix m r x).det = gamblerRuinCharacteristicValue r x m := by
  induction m using Nat.twoStepInduction with
  | zero =>
      -- Proof comment: the `0 × 0` determinant is the initial value of the scalar recursion.
      simp [gamblerRuinCharacteristicValue]
  | one =>
      -- Proof comment: the `1 × 1` tridiagonal block contains only the diagonal entry `x`.
      rw [Matrix.det_fin_one]
      simp [gamblerRuinCharacteristicValue, gamblerRuinInteriorMatrix]
  | more n ih₁ ih₂ =>
      let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := gamblerRuinInteriorMatrix (n + 2) r x
      have hdiagMatrix :
          A.submatrix Fin.succ (Fin.succAbove 0) = gamblerRuinInteriorMatrix (n + 1) r x := by
        simpa [A] using gamblerRuinInteriorMatrix_submatrix_succ_succ n r x
      have hdiag :
          (A.submatrix Fin.succ (Fin.succAbove 0)).det =
            gamblerRuinCharacteristicValue r x (n + 1) := by
        rw [hdiagMatrix]
        exact ih₂
      have htail :
          (∑ i : Fin n,
              (-1 : ℝ) ^ (i.succ.succ : ℕ) *
                A 0 i.succ.succ *
                (A.submatrix Fin.succ i.succ.succ.succAbove).det) = (0 : ℝ) := by
        classical
        show Finset.sum Finset.univ
            (fun i : Fin n ↦
              (-1 : ℝ) ^ (i.succ.succ : ℕ) *
                A 0 i.succ.succ *
                (A.submatrix Fin.succ i.succ.succ.succAbove).det) = 0
        refine Finset.sum_eq_zero ?_
        intro i hi
        rw [show A 0 i.succ.succ = 0 by
          have hneq : (0 : Fin (n + 2)) ≠ i.succ.succ := by
            simpa using (Fin.succ_ne_zero i.succ).symm
          simp [A, gamblerRuinInteriorMatrix, hneq]]
        simp
      -- Proof comment: the first-row Laplace expansion has only the diagonal and superdiagonal
      -- contributions, matching the textbook two-step recursion.
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, hdiag, htail]
      rw [show ((gamblerRuinInteriorMatrix (n + 2) r x).submatrix Fin.succ
          (Fin.succ 0).succAbove).det =
          -(1 - r) * gamblerRuinCharacteristicValue r x n by
        simpa [ih₁] using gamblerRuinInteriorStepMinor_det_eq n r x]
      simp [gamblerRuinCharacteristicValue, gamblerRuinInteriorMatrix]
      ring

/-- After removing the two absorbing boundary rows and columns from
`x I - P`, the remaining principal block is exactly the interior tridiagonal matrix. -/
private lemma gamblerRuinBoundaryMinor_submatrix_castSucc_eq_interior
    (n : ℕ) (r x : ℝ) :
    (((Matrix.scalar (Fin (n + 3)) x - gamblerRuinTransitionMatrixReal (n + 2) r).submatrix
        Fin.succ Fin.succ).submatrix Fin.castSucc Fin.castSucc) =
      gamblerRuinInteriorMatrix (n + 1) r x := by
  -- Proof comment: after shifting once past `0` and once past `N`, the remaining indices are the
  -- interior states `1, ..., N - 1`, so the diagonal and nearest-neighbor tests match verbatim.
  ext i j
  let i' : Fin (n + 3) := (Fin.castSucc i).succ
  let j' : Fin (n + 3) := (Fin.castSucc j).succ
  have hi0 : i' ≠ 0 := by
    dsimp [i']
    exact Fin.succ_ne_zero (Fin.castSucc i)
  have hj0 : j' ≠ 0 := by
    dsimp [j']
    exact Fin.succ_ne_zero (Fin.castSucc j)
  have hiLast : i' ≠ Fin.last (n + 2) := by
    dsimp [i']
    exact (Fin.succ_ne_last_iff _).2 (Fin.castSucc_ne_last i)
  have hjLast : j' ≠ Fin.last (n + 2) := by
    dsimp [j']
    exact (Fin.succ_ne_last_iff _).2 (Fin.castSucc_ne_last j)
  have hdiag : i' = j' ↔ i = j := by
    constructor
    · intro h
      apply Fin.ext
      have hval := congrArg Fin.val h
      dsimp [i', j'] at hval
      omega
    · intro h
      cases h
      rfl
  have hright :
      j'.1 = i'.1 + 1 ↔ j.1 = i.1 + 1 := by
    dsimp [i', j']
    omega
  have hleft :
      i'.1 = j'.1 + 1 ↔ i.1 = j.1 + 1 := by
    dsimp [i', j']
    omega
  by_cases hij : i = j
  · subst hij
    have hstep : ¬i.1 = i.1 + 1 := by
      omega
    simp [gamblerRuinInteriorMatrix, Matrix.submatrix_apply, gamblerRuinTransitionMatrixReal,
      i', hi0, hiLast]
  · have hneq : i' ≠ j' := by
      intro h
      exact hij (hdiag.mp h)
    by_cases hright0 : j.1 = i.1 + 1
    · have hleft0 : ¬i.1 = j.1 + 1 := by
        omega
      simp [gamblerRuinInteriorMatrix, Matrix.submatrix_apply, gamblerRuinTransitionMatrixReal,
        i', j', hi0, hiLast, hij, hneq, hright0]
    · by_cases hleft0 : i.1 = j.1 + 1
      · have hsub : -(1 - r) = r - 1 := by
          ring
        have hfar : ¬j.1 = j.1 + 1 + 1 := by
          omega
        simp [gamblerRuinInteriorMatrix, Matrix.submatrix_apply, gamblerRuinTransitionMatrixReal,
          i', j', hi0, hiLast, hij, hneq, hleft0, hsub, hfar]
      · simp [gamblerRuinInteriorMatrix, Matrix.submatrix_apply, gamblerRuinTransitionMatrixReal,
          i', j', hi0, hiLast, hij, hneq, hright0, hleft0]

/-- Once the first absorbing row and column are removed, the remaining
matrix still has a sparse boundary row contributing the second factor `x - 1`. -/
private lemma gamblerRuinBoundaryMinor_det_eq_linear_mul_interiorDet
    (n : ℕ) (r x : ℝ) :
    ((Matrix.scalar (Fin (n + 3)) x - gamblerRuinTransitionMatrixReal (n + 2) r).submatrix
      Fin.succ Fin.succ).det =
      (x - 1) * (gamblerRuinInteriorMatrix (n + 1) r x).det := by
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    (Matrix.scalar (Fin (n + 3)) x - gamblerRuinTransitionMatrixReal (n + 2) r).submatrix
      Fin.succ Fin.succ
  have htail :
      (∑ j : Fin (n + 1),
          (-1 : ℝ) ^ ((Fin.last (n + 1) : ℕ) + (Fin.castSucc j : ℕ)) *
            A (Fin.last (n + 1)) (Fin.castSucc j) *
            (A.submatrix (Fin.last (n + 1)).succAbove (Fin.castSucc j).succAbove).det) = 0 := by
    classical
    refine Finset.sum_eq_zero ?_
    intro j hj
    rw [show A (Fin.last (n + 1)) (Fin.castSucc j) = 0 by
      have hjLast : ((Fin.castSucc j).succ : Fin (n + 3)) ≠ Fin.last (n + 2) := by
        exact (Fin.succ_ne_last_iff _).2 (Fin.castSucc_ne_last j)
      have hjLast' : Fin.last (n + 2) ≠ ((Fin.castSucc j).succ : Fin (n + 3)) := by
        exact fun h ↦ hjLast h.symm
      simp [A, Matrix.diagonal, gamblerRuinTransitionMatrixReal, hjLast, hjLast']]
    simp
  have hminor :
      (A.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove).det =
        (gamblerRuinInteriorMatrix (n + 1) r x).det := by
    simpa [A] using
      congrArg Matrix.det (gamblerRuinBoundaryMinor_submatrix_castSucc_eq_interior n r x)
  have hsign :
      (-1 : ℝ) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) = 1 := by
    rw [show ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) = 2 * (n + 1) by
      simp [Fin.val_last, two_mul]]
    simp
  -- Proof comment: expand along the absorbing last row; all non-last entries vanish, and the
  -- remaining minor is exactly the interior block identified above.
  rw [Matrix.det_succ_row A (Fin.last (n + 1)), Fin.sum_univ_castSucc, htail, hsign, hminor]
  rw [show A (Fin.last (n + 1)) (Fin.last (n + 1)) = x - 1 by
    simp [A, gamblerRuinTransitionMatrixReal]]
  simp

/-- The determinant of `x I - P` factors into the two absorbing boundary
terms `(x - 1)^2` and the interior tridiagonal determinant. -/
private lemma gamblerRuinEvalDet_eq_boundarySquare_mul_interiorDet
    (n : ℕ) (r x : ℝ) :
    (Matrix.scalar (Fin (n + 3)) x - gamblerRuinTransitionMatrixReal (n + 2) r).det =
      (x - 1) ^ (2 : ℕ) * (gamblerRuinInteriorMatrix (n + 1) r x).det := by
  let A : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
    Matrix.scalar (Fin (n + 3)) x - gamblerRuinTransitionMatrixReal (n + 2) r
  have htail :
      (∑ j : Fin (n + 2),
          (-1 : ℝ) ^ (j.succ : ℕ) * A 0 j.succ *
            (A.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
    classical
    refine Finset.sum_eq_zero ?_
    intro j hj
    rw [show A 0 j.succ = 0 by
      have hj0 : (0 : Fin (n + 3)) ≠ j.succ := by
        exact fun h ↦ Fin.succ_ne_zero j h.symm
      simp [A, Matrix.diagonal, gamblerRuinTransitionMatrixReal, hj0]]
    simp
  -- Proof comment: expand the first row; only the absorbing `(0, 0)` entry survives, and its
  -- minor is the one-boundary determinant already computed.
  rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ, htail]
  rw [show A 0 0 = x - 1 by simp [A, gamblerRuinTransitionMatrixReal]]
  rw [show (A.submatrix Fin.succ (Fin.succAbove 0)).det =
      ((Matrix.scalar (Fin (n + 3)) x - gamblerRuinTransitionMatrixReal (n + 2) r).submatrix
        Fin.succ Fin.succ).det by
    simp [A]]
  rw [gamblerRuinBoundaryMinor_det_eq_linear_mul_interiorDet]
  norm_num
  ring

/-- In the normal form `N = n + 2`, the characteristic polynomial
evaluated at `x` is the absorbing square factor times the scalar recurrence value. -/
lemma
    gamblerRuinCharpolyEval_eq_boundarySquare_mul_characteristicValue
    (n : ℕ) {r x : ℝ} :
    (gamblerRuinTransitionMatrixReal (n + 2) r).charpoly.eval x =
      (1 - x) ^ (2 : ℕ) * gamblerRuinCharacteristicValue r x (n + 1) := by
  -- Proof comment: evaluate the characteristic polynomial as `det (x I - P)`, then substitute
  -- the boundary factorization and the interior determinant recursion.
  rw [Matrix.eval_charpoly, gamblerRuinEvalDet_eq_boundarySquare_mul_interiorDet,
    gamblerRuinInteriorMatrix_det_eq_characteristicValue]
  have hsq : (x - 1) ^ (2 : ℕ) = (1 - x) ^ (2 : ℕ) := by
    ring
  rw [hsq]

/-- In the strict interior regime `0 < r < 1`, the characteristic
polynomial roots are exactly the absorbing root `1` together with the cosine roots. -/
private lemma gamblerRuinCharpoly_isRoot_iff_interiorEval
    (N : ℕ) (hN : 2 ≤ N) {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Polynomial.IsRoot (gamblerRuinTransitionMatrixReal N r).charpoly x ↔
      x = 1 ∨ ∃ k ∈ Finset.Icc 1 (N - 1),
        x = gamblerRuinSigma r * Real.cos (Real.pi * k / N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    omega
  have hσne : gamblerRuinSigma r ≠ 0 := gamblerRuinSigma_ne_zero_of_pos hr0 hr1
  have hroot :
      Polynomial.IsRoot (gamblerRuinTransitionMatrixReal (n + 2) r).charpoly x ↔
        (1 - x) ^ (2 : ℕ) *
          (((-1 : ℝ) ^ (n + 1)) *
            ∏ k ∈ Finset.Icc 1 (n + 1),
              (gamblerRuinSigma r * Real.cos (Real.pi * k / (n + 2)) - x)) = 0 := by
    -- Proof comment: rewrite `charpoly.eval x` through the determinant factorization and then
    -- substitute the Chebyshev root product for the interior recurrence term.
    have hcharpolyEval :
        (gamblerRuinTransitionMatrixReal (n + 2) r).charpoly.eval x =
          (1 - x) ^ (2 : ℕ) * gamblerRuinCharacteristicValue r x (n + 1) :=
      gamblerRuinCharpolyEval_eq_boundarySquare_mul_characteristicValue
        (n := n) (r := r) (x := x)
    rw [Polynomial.IsRoot, hcharpolyEval]
    rw [gamblerRuinCharacteristicValue_eq_chebyshevEval hr0 hr1, Polynomial.Chebyshev.eval_U_real_eq_prod_Icc]
    have hfactor :
        (1 - x) ^ (2 : ℕ) *
            ((gamblerRuinSigma r / 2) ^ (n + 1) *
              ((2 : ℝ) ^ (n + 1) *
                ∏ k ∈ Finset.Icc 1 (n + 1),
                  (x / gamblerRuinSigma r -
                    Real.cos (Real.pi * k / ((((n + 1 : ℕ) : ℝ) + 1)))))) =
          (1 - x) ^ (2 : ℕ) *
            ((gamblerRuinSigma r / 2) ^ (n + 1) * (2 : ℝ) ^ (n + 1) *
              ∏ k ∈ Finset.Icc 1 (n + 1),
                (x / gamblerRuinSigma r -
                  Real.cos (Real.pi * k / ((((n + 1 : ℕ) : ℝ) + 1))))) := by
      ring
    have hden : ((n : ℝ) + (1 + 1)) = (n : ℝ) + 2 := by
      ring
    rw [hfactor]
    rw [scaledChebyshevRootProduct_eq_gamblerRuinProduct (x := x) (n := n + 1) hσne]
    constructor <;> intro h <;>
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm, hden] using h
  constructor
  · intro hx
    have hx' := hroot.mp hx
    rcases mul_eq_zero.mp hx' with hboundary | hinner
    · left
      have hx1 : 1 - x = 0 := by
        simpa [pow_two] using sq_eq_zero_iff.mp hboundary
      linarith
    · right
      have hprod :
          ∏ k ∈ Finset.Icc 1 (n + 1),
            (gamblerRuinSigma r * Real.cos (Real.pi * k / (n + 2)) - x) = 0 := by
        exact (mul_eq_zero.mp hinner).resolve_left (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
      rcases Finset.prod_eq_zero_iff.mp hprod with ⟨k, hk, hkzero⟩
      refine ⟨k, hk, ?_⟩
      have hkzero' :
          gamblerRuinSigma r * Real.cos (Real.pi * k / (((n + 2 : ℕ) : ℝ))) = x := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
          sub_eq_zero.mp hkzero
      exact hkzero'.symm
  · intro hx
    apply hroot.mpr
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · simp
    · have hprod :
        ∏ l ∈ Finset.Icc 1 (n + 1),
          (gamblerRuinSigma r * Real.cos (Real.pi * l / (n + 2)) -
            gamblerRuinSigma r * Real.cos (Real.pi * k / (n + 2))) = 0 := by
        exact Finset.prod_eq_zero_iff.mpr ⟨k, hk, by ring⟩
      simp [hprod]

/-- The characteristic polynomial roots are exactly the absorbing root
`1` together with the cosine roots `σ cos (π k / N)` for `k = 1, ..., N - 1`. -/
lemma gamblerRuinCharpoly_isRoot_iff
    (N : ℕ) (hN : 2 ≤ N) {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Polynomial.IsRoot (gamblerRuinTransitionMatrixReal N r).charpoly x ↔
      x = 1 ∨ ∃ k ∈ Finset.Icc 1 (N - 1),
        x = gamblerRuinSigma r * Real.cos (Real.pi * k / N) := by
  -- Route correction: the main theorem is now reduced to this polynomial root description.
  by_cases hrEndpoint : r = 0 ∨ r = 1
  · -- Proof comment: the degenerate endpoint chains are triangular, so their roots are already
    -- handled by the dedicated endpoint lemma.
    exact gamblerRuinCharpoly_isRoot_iff_endpoint N hN hrEndpoint
  have hr0' : 0 < r := by
    have hrne0 : 0 ≠ r := by
      intro h
      exact hrEndpoint (Or.inl h.symm)
    exact lt_of_le_of_ne hr0 hrne0
  have hr1' : r < 1 := by
    have hrne1 : r ≠ 1 := by
      intro h
      exact hrEndpoint (Or.inr h)
    exact lt_of_le_of_ne hr1 hrne1
  -- Proof comment: in the strict branch, the determinant bridge identifies the characteristic
  -- polynomial with the tridiagonal scalar recurrence solved above by Chebyshev polynomials.
  exact gamblerRuinCharpoly_isRoot_iff_interiorEval N hN hr0' hr1'

/-- For `2 ≤ N` and `0 ≤ r ≤ 1`, the real spectrum of the gambler's ruin transition matrix
on `{0, ..., N}` consists of the absorbing eigenvalue `1` and the cosine values
`σ cos (kπ / N)` for `k = 1, ..., N - 1`. -/
theorem gamblerRuin_spectrum_eq
    (N : ℕ) (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    spectrum ℝ (gamblerRuinTransitionMatrixReal N r) =
      {1} ∪ Set.range (gamblerRuinNontrivialEigenvalue N r) := by
  -- Proof comment: transport spectrum membership to characteristic-polynomial roots and then
  -- rewrite the cosine indexing into the `Fin (N - 1)` parametrization from the theorem statement.
  ext x
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [gamblerRuinCharpoly_isRoot_iff N hN hr0 hr1]
  constructor
  · intro hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · rcases (gamblerRuinNontrivialEigenvalue_range_iff N hN).2 hx with ⟨n, hn⟩
      exact Or.inr ⟨n, hn.symm⟩
  · intro hx
    rcases hx with rfl | ⟨n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr <| (gamblerRuinNontrivialEigenvalue_range_iff N hN).1 ⟨n, hn.symm⟩

/-- Each explicit cosine mode is bounded by the decay rate
`σ cos (π / N)`. -/
lemma gamblerRuinMode_abs_le_decayRate
    (N : ℕ) (hN : 2 ≤ N) {r : ℝ}
    (n : Fin (N - 1)) :
    |gamblerRuinNontrivialEigenvalue N r n| ≤ gamblerRuinDecayRate N r := by
  let θ : ℝ := (((n : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ)
  have hNreal : (2 : ℝ) ≤ N := by
    exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by
    linarith
  have hpiDiv_nonneg : 0 ≤ Real.pi / (N : ℝ) := by
    exact div_nonneg Real.pi_pos.le hNpos.le
  have hsigma_nonneg : 0 ≤ gamblerRuinSigma r := by
    simp [gamblerRuinSigma]
  have hθ_lower : Real.pi / (N : ℝ) ≤ θ := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℕ) := by
      exact_mod_cast Nat.zero_le (n : ℕ)
    have hmul : Real.pi ≤ (((n : ℕ) : ℝ) + 1) * Real.pi := by
      nlinarith [Real.pi_pos, hn_nonneg]
    simpa [θ, mul_comm, mul_left_comm, mul_assoc] using
      (div_le_div_iff_of_pos_right hNpos).2 hmul
  have hθ_upper : θ ≤ Real.pi - Real.pi / (N : ℝ) := by
    have hn_upper_nat : (n : ℕ) + 1 ≤ N - 1 := Nat.succ_le_of_lt n.2
    have hN_ge_one : 1 ≤ N := by
      linarith
    have hn_upper : (((n : ℕ) : ℝ) + 1) ≤ ((N - 1 : ℕ) : ℝ) := by
      have hn_upper_cast : (((n : ℕ) + 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast hn_upper_nat
      simpa [Nat.cast_add] using hn_upper_cast
    have hmul : ((((n : ℕ) : ℝ) + 1) * Real.pi) ≤ ((N - 1 : ℕ) : ℝ) * Real.pi := by
      nlinarith [Real.pi_pos, hn_upper]
    have hdiv :
        θ ≤ (((N - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) := by
      simpa [θ, mul_comm, mul_left_comm, mul_assoc] using
        (div_le_div_iff_of_pos_right hNpos).2 hmul
    have hrewrite :
        (((N - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) = Real.pi - Real.pi / (N : ℝ) := by
      rw [Nat.cast_sub hN_ge_one]
      norm_num
      have hNne : (N : ℝ) ≠ 0 := by
        positivity
      field_simp [hNne]
    simpa [hrewrite] using hdiv
  have hθ_nonneg : 0 ≤ θ := by
    linarith [hθ_lower, Real.pi_pos]
  have hθ_le_pi : θ ≤ Real.pi := by
    linarith [hθ_upper, hpiDiv_nonneg]
  have habsCos : |Real.cos θ| ≤ Real.cos (Real.pi / (N : ℝ)) := by
    by_cases hhalf : θ ≤ Real.pi / 2
    · -- Proof comment: on `[0, π / 2]`, `cos` is nonnegative and decreases with the angle.
      have hcos_nonneg : 0 ≤ Real.cos θ := by
        refine Real.cos_nonneg_of_mem_Icc ?_
        constructor <;> linarith
      rw [abs_of_nonneg hcos_nonneg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hpiDiv_nonneg hθ_le_pi hθ_lower
    · have hhalf' : Real.pi / 2 ≤ θ := by
        linarith
      have hmirror_nonneg : 0 ≤ Real.pi - θ := by
        linarith
      have hmirror_le_pi : Real.pi - θ ≤ Real.pi := by
        linarith
      have hmirror_lower : Real.pi / (N : ℝ) ≤ Real.pi - θ := by
        linarith [hθ_upper]
      have hcos_nonpos : Real.cos θ ≤ 0 := by
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hhalf' (by linarith [hθ_le_pi])
      -- Proof comment: on `[π / 2, π]`, reflect across `π / 2` using
      -- `cos (π - θ) = -cos θ`.
      rw [abs_of_nonpos hcos_nonpos, ← Real.cos_pi_sub θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hpiDiv_nonneg hmirror_le_pi hmirror_lower
  -- Proof comment: once the cosine mode is bounded, multiply by the nonnegative prefactor `σ`.
  calc
    |gamblerRuinNontrivialEigenvalue N r n|
        = |gamblerRuinSigma r * Real.cos θ| := by
            simp [gamblerRuinNontrivialEigenvalue, θ]
    _ = gamblerRuinSigma r * |Real.cos θ| := by
          rw [abs_mul, abs_of_nonneg hsigma_nonneg]
    _ ≤ gamblerRuinSigma r * Real.cos (Real.pi / (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left habsCos hsigma_nonneg
    _ = gamblerRuinDecayRate N r := by
          simp [gamblerRuinDecayRate]

-- Proof sketch: combine `gamblerRuin_spectrum_eq` with the monotonicity of `cos` on `[0, π]`; the
-- nontrivial eigenvalues are `σ cos (kπ / N)` with `1 ≤ k ≤ N - 1`, so the largest modulus among
-- them is attained at `k = 1` and equals `σ cos (π / N)`.
/-- Every non-absorbing spectral value of the gambler's ruin chain is bounded in modulus by the
explicit rate `σ cos (π / N)`. -/
theorem gamblerRuin_nontrivial_spectral_bound
    (N : ℕ) (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ (gamblerRuinTransitionMatrixReal N r)) (hx1 : x ≠ 1) :
    |x| ≤ gamblerRuinDecayRate N r := by
  -- Proof comment: the explicit spectrum theorem reduces every non-absorbing spectral value to one
  -- of the cosine modes.
  have hx' : x = 1 ∨ ∃ n : Fin (N - 1), x = gamblerRuinNontrivialEigenvalue N r n := by
    rw [gamblerRuin_spectrum_eq N hN hr0 hr1] at hx
    rcases hx with hx | hx
    · exact Or.inl (by simpa [Set.mem_singleton_iff] using hx)
    · rcases hx with ⟨n, hn⟩
      exact Or.inr ⟨n, hn.symm⟩
  rcases hx' with rfl | ⟨n, rfl⟩
  · exact (hx1 rfl).elim
  · -- Proof comment: the remaining branch is the standalone mode estimate above.
    exact gamblerRuinMode_abs_le_decayRate N hN n

open Polynomial

/-- The signed characteristic-polynomial family for the real gambler's ruin transition matrices.
The first two values are `(1 - X)^2` and `-X * (1 - X)^2`. Each later value is obtained
from the preceding two with coefficients `-X` and `-C (r * (1 - r))`. -/
@[expose] def gamblerRuinCharacteristicPolynomial (r : ℝ) : ℕ → ℝ[X]
  | 0 => (1 - X) ^ 2
  | 1 => -X * (1 - X) ^ 2
  | n + 2 =>
      -X * gamblerRuinCharacteristicPolynomial r (n + 1) -
        C (r * (1 - r)) * gamblerRuinCharacteristicPolynomial r n

/-- The index-zero polynomial is the absorbing boundary factor `(1 - X)^2`. -/
theorem gamblerRuinCharacteristicPolynomial_chi_one (r : ℝ) :
    gamblerRuinCharacteristicPolynomial r 0 = (1 - X) ^ 2 := by
  -- Proof comment: the `0`-th clause of the recursive definition is exactly `χ₁ = (1 - X)^2`.
  rfl

/-- The index-one polynomial is the absorbing boundary factor multiplied by `-X`. -/
theorem gamblerRuinCharacteristicPolynomial_chi_two (r : ℝ) :
    gamblerRuinCharacteristicPolynomial r 1 = -X * (1 - X) ^ 2 := by
  -- Proof comment: the `1`-st clause of the recursive definition is exactly `χ₂ = -X (1 - X)^2`.
  rfl

/-- The signed gambler's ruin polynomials satisfy a two-step recurrence with coefficients
`-X` and `-C (r * (1 - r))`. -/
theorem gamblerRuinCharacteristicPolynomial_recurrence (r : ℝ) (N : ℕ) :
    gamblerRuinCharacteristicPolynomial r (N + 2) =
      -X * gamblerRuinCharacteristicPolynomial r (N + 1) -
        C (r * (1 - r)) * gamblerRuinCharacteristicPolynomial r N := by
  -- Proof comment: the recursive clause of `gamblerRuinCharacteristicPolynomial` is precisely
  -- the shifted recursion `(18.15)`.
  rfl

/-- Evaluating the signed gambler's ruin polynomial at `x` gives the scalar recurrence value
multiplied by the absorbing boundary factor `(1 - x)^2` and the sign `(-1)^n`. -/
lemma gamblerRuinCharacteristicPolynomial_eval (r x : ℝ) (n : ℕ) :
    (gamblerRuinCharacteristicPolynomial r n).eval x =
      ((-1 : ℝ) ^ n) * (1 - x) ^ (2 : ℕ) * gamblerRuinCharacteristicValue r x n := by
  induction n using Nat.twoStepInduction with
  | zero =>
      -- Proof comment: the initial polynomial `χ₁` evaluates to the boundary square factor.
      simp [gamblerRuinCharacteristicPolynomial_chi_one, gamblerRuinCharacteristicValue]
  | one =>
      -- Proof comment: the initial polynomial `χ₂` adds the extra factor `-x`.
      simp [gamblerRuinCharacteristicPolynomial_chi_two, gamblerRuinCharacteristicValue]
      ring
  | more n ih1 ih2 =>
      -- Proof comment: evaluate the polynomial recursion termwise and match it with the scalar
      -- recursion defining `gamblerRuinCharacteristicValue`.
      rw [gamblerRuinCharacteristicPolynomial_recurrence]
      simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, ih1, ih2,
        gamblerRuinCharacteristicValue]
      ring

/-- Both states of the two-state gambler's ruin transition matrix are absorbing, so its
characteristic polynomial is `(1 - X)^2` for every real `r`. -/
lemma gamblerRuinTransitionMatrixReal_charpoly_one (r : ℝ) :
    (gamblerRuinTransitionMatrixReal 1 r).charpoly = (1 - X) ^ 2 := by
  have hId : gamblerRuinTransitionMatrixReal 1 r = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    -- Proof comment: when `N = 1`, both states are boundary states, so every off-diagonal entry
    -- vanishes and the two diagonal entries are `1`.
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamblerRuinTransitionMatrixReal]
  calc
    (gamblerRuinTransitionMatrixReal 1 r).charpoly = (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly := by
      rw [hId]
    _ = (X - 1) ^ 2 := by
      simpa using (Matrix.charpoly_one (n := Fin 2) (R := ℝ))
    _ = (1 - X) ^ 2 := by
      ring

/-- For `0 < r < 1`, the scaled Chebyshev polynomial of the second kind with the signed
absorbing boundary factor evaluates to the scalar recurrence value times
`(-1)^n * (1 - x)^2`. -/
private lemma gamblerRuinScaledChebyshevPolynomial_eval {r x : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (C (((-1 : ℝ) ^ n) * ((gamblerRuinSigma r / 2) ^ n)) * (1 - X) ^ 2 *
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).comp (C ((gamblerRuinSigma r)⁻¹) * X)).eval x =
      ((-1 : ℝ) ^ n) * (1 - x) ^ (2 : ℕ) * gamblerRuinCharacteristicValue r x n := by
  -- Proof comment: evaluate the closed-form polynomial termwise and then substitute the imported
  -- scalar Chebyshev formula for `gamblerRuinCharacteristicValue`.
  rw [gamblerRuinCharacteristicValue_eq_chebyshevEval hr0 hr1]
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  simp [div_eq_mul_inv, mul_assoc, mul_comm]

/-- The monic characteristic polynomial of the real gambler's ruin transition matrix on
`{0, ..., N + 1}` is the signed recurrence polynomial at index `N` multiplied by
`(-1)^N`. The sign comes from reversing the matrix subtraction in dimension `N + 2`. -/
theorem gamblerRuinTransitionMatrixReal_charpoly_eq_signed (r : ℝ) (N : ℕ) :
    (gamblerRuinTransitionMatrixReal (N + 1) r).charpoly =
      C ((-1 : ℝ) ^ N) * gamblerRuinCharacteristicPolynomial r N := by
  cases N with
  | zero =>
      -- Proof comment: the two-state matrix is the identity, so its characteristic polynomial is
      -- exactly `χ₁`.
      simp [gamblerRuinTransitionMatrixReal_charpoly_one,
        gamblerRuinCharacteristicPolynomial_chi_one]
  | succ n =>
      apply Polynomial.funext
      intro x
      -- Proof comment: both sides evaluate to the same absorbing boundary factor times the same
      -- scalar characteristic value.
      calc
        ((gamblerRuinTransitionMatrixReal (n + 2) r).charpoly).eval x =
            (1 - x) ^ (2 : ℕ) * gamblerRuinCharacteristicValue r x (n + 1) := by
          rw [gamblerRuinCharpolyEval_eq_boundarySquare_mul_characteristicValue]
        _ = (C ((-1 : ℝ) ^ (n + 1)) * gamblerRuinCharacteristicPolynomial r (n + 1)).eval x := by
          have hsign : ((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 1)) = 1 := by
            calc
              ((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 1)) =
                  (((-1 : ℝ) * (-1 : ℝ)) ^ (n + 1)) := by
                rw [← mul_pow]
              _ = 1 := by simp
          calc
            (1 - x) ^ (2 : ℕ) * gamblerRuinCharacteristicValue r x (n + 1)
                = (((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 1))) *
                    ((1 - x) ^ (2 : ℕ) * gamblerRuinCharacteristicValue r x (n + 1)) := by
                  rw [hsign, one_mul]
            _ = (C ((-1 : ℝ) ^ (n + 1)) *
                  gamblerRuinCharacteristicPolynomial r (n + 1)).eval x := by
                  simp [Polynomial.eval_mul, gamblerRuinCharacteristicPolynomial_eval, mul_assoc,
                    mul_left_comm, mul_comm]

/-- For `0 < r < 1` and `1 ≤ N`, the signed gambler's ruin polynomial at index `N - 1`
is the Chebyshev polynomial of the second kind scaled by
`(-1)^(N - 1) * (gamblerRuinSigma r / 2)^(N - 1)` and the absorbing boundary factor
`(1 - X)^2`, with its variable divided by `gamblerRuinSigma r`. -/
theorem gamblerRuinCharacteristicPolynomial_eq_scaled_chebyshevU
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) (hN : 1 ≤ N) :
    gamblerRuinCharacteristicPolynomial r (N - 1) =
      C (((-1 : ℝ) ^ (N - 1)) * ((gamblerRuinSigma r / 2) ^ (N - 1))) *
        (1 - X) ^ 2 *
        (Polynomial.Chebyshev.U ℝ (((N - 1 : ℕ) : ℤ))).comp
          (C ((gamblerRuinSigma r)⁻¹) * X) := by
  cases N with
  | zero =>
      cases Nat.not_succ_le_zero 0 hN
  | succ n =>
      -- Proof comment: after rewriting `N = n + 1`, both polynomials have the same evaluation at
      -- every real `x`, so polynomial extensionality finishes the proof.
      apply Polynomial.funext
      intro x
      rw [gamblerRuinCharacteristicPolynomial_eval]
      symm
      simpa using gamblerRuinScaledChebyshevPolynomial_eval (r := r) (x := x) hr0 hr1 n

/-- If `x ∈ (-σ, σ)` for the gambler's ruin scale `σ`, then `σ > 0`. -/
private lemma gamblerRuinSigma_pos_of_mem_Ioo {r x : ℝ}
    (hx : x ∈ Set.Ioo (-(gamblerRuinSigma r)) (gamblerRuinSigma r)) :
    0 < gamblerRuinSigma r := by
  -- Proof comment: the two strict inequalities imply `-σ < σ`, hence `σ > 0`.
  linarith only [hx.1, hx.2]

/-- Dividing a point in `(-σ, σ)` by the gambler's ruin scale `σ` gives a point in `(-1, 1)`. -/
private lemma abs_div_gamblerRuinSigma_lt_one {r x : ℝ}
    (hx : x ∈ Set.Ioo (-(gamblerRuinSigma r)) (gamblerRuinSigma r)) :
    |x / gamblerRuinSigma r| < 1 := by
  let σ := gamblerRuinSigma r
  have hσpos : 0 < σ := by
    simpa [σ] using gamblerRuinSigma_pos_of_mem_Ioo (r := r) (x := x) hx
  -- Proof comment: divide the interval bounds by the positive scale `σ`.
  refine abs_lt.mpr ?_
  constructor
  · exact (lt_div_iff₀ hσpos).2 (by simpa [σ] using hx.1)
  · exact (div_lt_iff₀ hσpos).2 (by simpa [σ] using hx.2)

/-- If `x ∈ (-σ, σ)` for the gambler's ruin scale `σ`, then `σ² = 4 r (1 - r)`. -/
private lemma gamblerRuinSigma_sq_of_mem_Ioo {r x : ℝ}
    (hx : x ∈ Set.Ioo (-(gamblerRuinSigma r)) (gamblerRuinSigma r)) :
    gamblerRuinSigma r ^ (2 : ℕ) = 4 * r * (1 - r) := by
  have hσpos := gamblerRuinSigma_pos_of_mem_Ioo (r := r) (x := x) hx
  have hradicand : 0 < 4 * r * (1 - r) := by
    -- Proof comment: a positive square root can only come from a positive radicand.
    exact Real.sqrt_pos.mp (by simpa [gamblerRuinSigma] using hσpos)
  -- Proof comment: now `sq_sqrt` identifies the square of `σ` with its radicand.
  rw [gamblerRuinSigma]
  exact Real.sq_sqrt hradicand.le

/-- On `(-σ, σ)`, the signed gambler's ruin polynomial evaluates to `U_n(x / σ)`
times the signed scale factor and the absorbing boundary factor `(1 - x)^2`. -/
private lemma gamblerRuinCharacteristicPolynomial_eval_eq_chebyshevU {r x : ℝ}
    (hx : x ∈ Set.Ioo (-(gamblerRuinSigma r)) (gamblerRuinSigma r)) (n : ℕ) :
    (gamblerRuinCharacteristicPolynomial r n).eval x =
      (-1 : ℝ) ^ n * (gamblerRuinSigma r / 2) ^ n * (1 - x) ^ (2 : ℕ) *
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (x / gamblerRuinSigma r) := by
  have hσpos := gamblerRuinSigma_pos_of_mem_Ioo hx
  have hσsq := gamblerRuinSigma_sq_of_mem_Ioo hx
  have hprod : 0 < r * (1 - r) := by
    nlinarith only [hσsq, mul_pos hσpos hσpos]
  have hr0 : 0 < r := by
    apply lt_of_not_ge
    intro hr
    exact hprod.not_ge (mul_nonpos_of_nonpos_of_nonneg hr (by linarith))
  have hr1 : r < 1 := by
    apply lt_of_not_ge
    intro hr
    exact hprod.not_ge (mul_nonpos_of_nonneg_of_nonpos hr0.le (sub_nonpos.mpr hr))
  rw [gamblerRuinCharacteristicPolynomial_eval,
    gamblerRuinCharacteristicValue_eq_chebyshevEval hr0 hr1]
  ac_rfl

/-- Multiplying the normalized Chebyshev root product by `(-1)^n (σ / 2)^n 2^n`
gives the product of the factors `σ cos (π k / (n + 1)) - x` when `σ ≠ 0`. -/
private lemma signedScaledChebyshevRootProduct_eq_gamblerRuinProduct {σ x : ℝ} {n : ℕ} (hσne : σ ≠ 0) :
    (-1 : ℝ) ^ n * (σ / 2) ^ n * (2 : ℝ) ^ n *
        ∏ k ∈ Finset.Icc 1 n, (x / σ - Real.cos (Real.pi * k / (n + 1))) =
      ∏ k ∈ Finset.Icc 1 n, (σ * Real.cos (Real.pi * k / (n + 1)) - x) := by
  rw [mul_assoc ((-1 : ℝ) ^ n) ((σ / 2) ^ n), mul_assoc ((-1 : ℝ) ^ n),
    scaledChebyshevRootProduct_eq_gamblerRuinProduct hσne, ← mul_assoc, ← mul_pow]
  simp

/-- For `N ≥ 2` and `x ∈ (-σ, σ)`, the signed gambler's ruin polynomial at index
`N - 1` evaluates both to a sine quotient at `arccos (x / σ)` with its signed scale factor
and to the product over the roots `σ cos (π k / N)` for `1 ≤ k ≤ N - 1`.
Both forms include the absorbing boundary factor `(1 - x)^2`. -/
theorem gamblerRuinCharacteristicPolynomial_eval_eq_sine_and_prod
    (r : ℝ) (N : ℕ) (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(gamblerRuinSigma r)) (gamblerRuinSigma r)) :
    (gamblerRuinCharacteristicPolynomial r (N - 1)).eval x =
        (-1 : ℝ) ^ (N - 1) * (gamblerRuinSigma r / 2) ^ (N - 1) * (1 - x) ^ (2 : ℕ) *
          (Real.sin (N * Real.arccos (x / gamblerRuinSigma r)) /
            Real.sqrt (1 - (x / gamblerRuinSigma r) ^ (2 : ℕ))) ∧
      (gamblerRuinCharacteristicPolynomial r (N - 1)).eval x =
        (1 - x) ^ (2 : ℕ) *
          ∏ k ∈ Finset.Icc 1 (N - 1),
            (gamblerRuinSigma r * Real.cos (Real.pi * k / N) - x) := by
  let σ := gamblerRuinSigma r
  let n := N - 1
  have hn : n + 1 = N := by
    dsimp [n]
    omega
  have hnReal : (n : ℝ) + 1 = N := by
    exact_mod_cast hn
  have hσpos : 0 < σ := gamblerRuinSigma_pos_of_mem_Ioo hx
  have hσne : σ ≠ 0 := hσpos.ne'
  have hy : |x / σ| < 1 := abs_div_gamblerRuinSigma_lt_one hx
  have hEval := gamblerRuinCharacteristicPolynomial_eval_eq_chebyshevU hx n
  constructor
  · -- Proof comment: plug the Chebyshev bridge into the trigonometric evaluation formula for `U_n`.
    calc
      (gamblerRuinCharacteristicPolynomial r (N - 1)).eval x =
          (-1 : ℝ) ^ n * (σ / 2) ^ n * (1 - x) ^ (2 : ℕ) *
            (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (x / σ) := hEval
      _ =
          (-1 : ℝ) ^ n * (σ / 2) ^ n * (1 - x) ^ (2 : ℕ) *
            (Real.sin ((n + 1 : ℝ) * Real.arccos (x / σ)) /
              Real.sqrt (1 - (x / σ) ^ (2 : ℕ))) := by
        rw [Polynomial.Chebyshev.eval_U_real_eq_sin_arccos hy]
      _ =
          (-1 : ℝ) ^ (N - 1) * (gamblerRuinSigma r / 2) ^ (N - 1) * (1 - x) ^ (2 : ℕ) *
            (Real.sin (N * Real.arccos (x / gamblerRuinSigma r)) /
              Real.sqrt (1 - (x / gamblerRuinSigma r) ^ (2 : ℕ))) := by
        rw [hnReal]
  · -- Proof comment: use the root factorization of `U_n` and then cancel the scaling constants.
    calc
      (gamblerRuinCharacteristicPolynomial r (N - 1)).eval x =
          (-1 : ℝ) ^ n * (σ / 2) ^ n * (1 - x) ^ (2 : ℕ) *
            (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (x / σ) := hEval
      _ =
          (-1 : ℝ) ^ n * (σ / 2) ^ n * (1 - x) ^ (2 : ℕ) *
            ((2 : ℝ) ^ n *
              ∏ k ∈ Finset.Icc 1 n, (x / σ - Real.cos (Real.pi * k / (n + 1)))) := by
        rw [Polynomial.Chebyshev.eval_U_real_eq_prod_Icc]
      _ =
          (1 - x) ^ (2 : ℕ) *
            (((-1 : ℝ) ^ n * (σ / 2) ^ n * (2 : ℝ) ^ n) *
              ∏ k ∈ Finset.Icc 1 n, (x / σ - Real.cos (Real.pi * k / (n + 1)))) := by
        ac_rfl
      _ =
          (1 - x) ^ (2 : ℕ) *
            ∏ k ∈ Finset.Icc 1 n, (σ * Real.cos (Real.pi * k / (n + 1)) - x) := by
        rw [signedScaledChebyshevRootProduct_eq_gamblerRuinProduct (n := n) (σ := σ) (x := x) hσne]
      _ =
          (1 - x) ^ (2 : ℕ) *
            ∏ k ∈ Finset.Icc 1 (N - 1), (gamblerRuinSigma r * Real.cos (Real.pi * k / N) - x) := by
        rw [hnReal]

end ProbabilityTheory
