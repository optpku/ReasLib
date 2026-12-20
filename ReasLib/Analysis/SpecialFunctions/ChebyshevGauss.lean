/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss

-- The proof of unweighted vanishing unfolds the weighted quadrature sum.
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss

/-!
# Discrete orthogonality on the Chebyshev–Gauss grid

On the grid of angles `(2i + 1)π / (2n)`, the first `n` cosine modes are
orthogonal for the unweighted sum. Their squared norms are `n` for the
constant mode and `n / 2` for the other modes. Evaluating first-kind Chebyshev
polynomials at the cosines of these angles gives the same identities.

The module also gives vanishing sums for modes whose index is not divisible
by `2n`, and a geometric-sum formula for the complex exponential modes.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 5.
-/

public section

open scoped BigOperators

namespace Polynomial.Chebyshev

/-- The product of two Chebyshev polynomials with indices in `Fin n` has degree less
than `2 * n`. -/
lemma degree_mul_T_lt_two_mul (n : ℕ) (j k : Fin n) :
    ((Polynomial.Chebyshev.T ℝ (j : ℤ)) * Polynomial.Chebyshev.T ℝ (k : ℤ)).degree < 2 * n := by
  -- Bound the product degree by the sum of the Chebyshev degrees.
  have hj : (Polynomial.Chebyshev.T ℝ (j : ℤ)).natDegree ≤ j := by
    simp [Polynomial.Chebyshev.natDegree_T]
  have hk : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree ≤ k := by
    simp [Polynomial.Chebyshev.natDegree_T]
  have hmul :
      (((Polynomial.Chebyshev.T ℝ (j : ℤ)) * Polynomial.Chebyshev.T ℝ (k : ℤ))).natDegree ≤
        (j : ℕ) + k :=
    Polynomial.natDegree_mul_le_of_le hj hk
  have hjk : (j : ℕ) + k < 2 * n := by
    omega
  have hdeg :
      (((Polynomial.Chebyshev.T ℝ (j : ℤ)) * Polynomial.Chebyshev.T ℝ (k : ℤ))).degree ≤
        ((j : ℕ) + k : ℕ) :=
    Polynomial.degree_le_of_natDegree_le hmul
  exact lt_of_le_of_lt hdeg (by exact_mod_cast hjk)

/-- The zero Chebyshev mode contributes one at each odd Chebyshev–Gauss node,
so its unweighted sum is `n`. -/
lemma sum_eval_T_zero_gauss (n : ℕ) :
    ∑ i : Fin n,
      (Polynomial.Chebyshev.T ℝ 0).eval
        (Real.cos ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) = n := by
  -- The zero Chebyshev mode is the constant polynomial `1`.
  simp

/-- The unweighted sum of an integer Chebyshev mode over the odd Chebyshev–Gauss nodes
vanishes if its index is not divisible by `2 * n`. -/
lemma sum_eval_T_gauss_eq_zero_of_not_dvd (n : ℕ) (m : ℤ)
    (hm : ¬ (2 * n : ℤ) ∣ m) :
    ∑ i : Fin n,
      (Polynomial.Chebyshev.T ℝ m).eval
        (Real.cos ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hscale : Real.pi / (n : ℝ) ≠ 0 :=
      div_ne_zero Real.pi_ne_zero (by exact_mod_cast hn)
    have hsum := sumZeroes_T_of_not_dvd hm
    rw [sumZeroes, mul_eq_zero_iff_left hscale] at hsum
    rw [Fin.sum_univ_eq_sum_range
      (f := fun i : ℕ ↦ (T ℝ m).eval (Real.cos ((2 * (i : ℝ) + 1) / (2 * n) * Real.pi)))]
    exact hsum

/-- On a nonempty odd Chebyshev–Gauss grid, the unweighted inner product of two
Chebyshev modes indexed by `Fin n` is zero off the diagonal, `n` for the constant
mode, and `n / 2` for the other diagonal entries. -/
lemma sum_eval_T_mul_eval_T_gauss (n : ℕ) (hn : n ≠ 0) (j k : Fin n) :
    ∑ i : Fin n,
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval
          (Real.cos ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) *
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval
          (Real.cos ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) =
      if j = k then if j.1 = 0 then (n : ℝ) else (n : ℝ) / 2 else 0 := by
  let node : Fin n → ℝ := fun i ↦ Real.cos ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))
  have hproduct :
      2 * ∑ i : Fin n,
        (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (node i) *
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (node i) =
        ∑ i : Fin n, (Polynomial.Chebyshev.T ℝ ((j : ℤ) + k)).eval (node i) +
          ∑ i : Fin n, (Polynomial.Chebyshev.T ℝ ((j : ℤ) - k)).eval (node i) := by
    -- Evaluate `T_mul_T` at each node and sum the resulting identity.
    calc
      2 * ∑ i : Fin n,
          (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (node i) *
            (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (node i) =
          ∑ i : Fin n,
            ((Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (node i) +
                (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (node i)) *
              (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (node i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = ∑ i : Fin n,
            ((Polynomial.Chebyshev.T ℝ ((j : ℤ) + k)).eval (node i) +
              (Polynomial.Chebyshev.T ℝ ((j : ℤ) - k)).eval (node i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpoint :=
          congrArg (fun P : Polynomial ℝ => P.eval (node i))
            (Polynomial.Chebyshev.T_mul_T (R := ℝ) (j : ℤ) (k : ℤ))
        simpa [two_mul, mul_assoc, mul_left_comm, mul_comm] using hpoint
      _ = ∑ i : Fin n, (Polynomial.Chebyshev.T ℝ ((j : ℤ) + k)).eval (node i) +
            ∑ i : Fin n, (Polynomial.Chebyshev.T ℝ ((j : ℤ) - k)).eval (node i) := by
        rw [Finset.sum_add_distrib]
  by_cases hjk : j = k
  · subst hjk
    by_cases hj0 : j.1 = 0
    · have hj : j = ⟨0, Nat.pos_of_ne_zero hn⟩ := by
        apply Fin.ext
        simpa using hj0
      subst hj
      -- The zero-frequency diagonal case is the constant-one sum.
      simp
    · have hj_pos : 0 < (j : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero hj0
      have hj_lt : (j : ℤ) < n := by
        exact_mod_cast j.2
      have htwoj_pos : 0 < 2 * (j : ℤ) := by
        omega
      have htwoj_lt : 2 * (j : ℤ) < 2 * n := by
        omega
      have htwo_n_pos : 0 < (2 * n : ℤ) := by
        omega
      have htwoj_not_dvd : ¬ (2 * n : ℤ) ∣ 2 * (j : ℤ) := by
        refine (Int.not_dvd_iff_lt_mul_succ (2 * (j : ℤ)) htwo_n_pos).mpr ?_
        refine ⟨0, ?_⟩
        constructor
        · simpa using htwoj_pos
        · omega
      have hsumDouble :
          ∑ i : Fin n, (Polynomial.Chebyshev.T ℝ ((j : ℤ) + j)).eval (node i) = 0 := by
        simpa [node, two_mul] using sum_eval_T_gauss_eq_zero_of_not_dvd n (2 * (j : ℤ)) htwoj_not_dvd
      have hsumZero :
          ∑ i : Fin n, (Polynomial.Chebyshev.T ℝ ((j : ℤ) - j)).eval (node i) = n := by
        rw [sub_self]
        exact sum_eval_T_zero_gauss n
      have hsum :
          ∑ i : Fin n,
            (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (node i) *
              (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (node i) = (n : ℝ) / 2 := by
        -- The nonzero diagonal leaves only the zero mode after `T_mul_T`.
        rw [hsumDouble, hsumZero] at hproduct
        nlinarith
      simpa [node, hj0] using hsum
  · have hj_lt : (j : ℤ) < n := by
      exact_mod_cast j.2
    have hk_lt : (k : ℤ) < n := by
      exact_mod_cast k.2
    have hplus_pos : 0 < (j : ℤ) + k := by
      by_cases hj0 : j.1 = 0
      · have hk0 : k.1 ≠ 0 := by
          intro hk0
          apply hjk
          exact Fin.ext (hj0.trans hk0.symm)
        have hk_pos : 0 < (k : ℤ) := by
          exact_mod_cast Nat.pos_of_ne_zero hk0
        omega
      · have hj_pos : 0 < (j : ℤ) := by
          exact_mod_cast Nat.pos_of_ne_zero hj0
        omega
    have hplus_not_dvd : ¬ (2 * n : ℤ) ∣ (j : ℤ) + k := by
      have hplus_lt : (j : ℤ) + k < 2 * n := by
        omega
      have htwo_n_pos : 0 < (2 * n : ℤ) := by
        omega
      refine (Int.not_dvd_iff_lt_mul_succ ((j : ℤ) + k) htwo_n_pos).mpr ?_
      refine ⟨0, ?_⟩
      constructor
      · simpa using hplus_pos
      · simpa using hplus_lt
    have hsub_ne : (j : ℤ) - k ≠ 0 := by
      intro hsub
      have hEqInt : (j : ℤ) = k := by
        linarith
      apply hjk
      apply Fin.ext
      exact Int.ofNat.inj hEqInt
    have hminus_not_dvd : ¬ (2 * n : ℤ) ∣ (j : ℤ) - k := by
      have hminus_low : -(2 * n : ℤ) < (j : ℤ) - k := by
        omega
      have hminus_high : (j : ℤ) - k < 2 * n := by
        omega
      have htwo_n_pos : 0 < (2 * n : ℤ) := by
        omega
      by_cases hminus_pos : 0 < (j : ℤ) - k
      · refine (Int.not_dvd_iff_lt_mul_succ ((j : ℤ) - k) htwo_n_pos).mpr ?_
        refine ⟨0, ?_⟩
        constructor
        · simpa using hminus_pos
        · simpa using hminus_high
      · have hminus_neg : (j : ℤ) - k < 0 := by
          have hminus_nonpos : (j : ℤ) - k ≤ 0 := by
            linarith
          exact lt_of_le_of_ne hminus_nonpos hsub_ne
        refine (Int.not_dvd_iff_lt_mul_succ ((j : ℤ) - k) htwo_n_pos).mpr ?_
        refine ⟨-1, ?_⟩
        constructor
        · simpa using hminus_low
        · simpa using hminus_neg
    have hsumPlus :
        ∑ i : Fin n, (Polynomial.Chebyshev.T ℝ ((j : ℤ) + k)).eval (node i) = 0 := by
      simpa [node] using sum_eval_T_gauss_eq_zero_of_not_dvd n ((j : ℤ) + k) hplus_not_dvd
    have hsumMinus :
        ∑ i : Fin n, (Polynomial.Chebyshev.T ℝ ((j : ℤ) - k)).eval (node i) = 0 := by
      simpa [node] using sum_eval_T_gauss_eq_zero_of_not_dvd n ((j : ℤ) - k) hminus_not_dvd
    have hsum :
        ∑ i : Fin n,
          (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (node i) *
            (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (node i) = 0 := by
      -- Off-diagonal modes leave only vanishing nonzero frequencies.
      rw [hsumPlus, hsumMinus] at hproduct
      nlinarith
    simpa [node, hjk] using hsum

end Polynomial.Chebyshev

namespace Complex

/-- For nonzero `n`, the complex phase step `exp (m / n * π * I)` differs from one
if the integer mode `m` is not divisible by `2 * n`. -/
lemma exp_int_mul_pi_div_ne_one_of_not_dvd {n : ℕ} {m : ℤ} (hn : n ≠ 0)
    (hm : ¬ (2 * n : ℤ) ∣ m) :
    exp (m / n * Real.pi * I) ≠ 1 := by
  -- Convert `exp z = 1` into an integral multiple of `2 * π * I`.
  contrapose! hm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hm
  have hmul : m = 2 * n * k := by
    apply (@Int.cast_inj ℂ _ _).mp
    linear_combination
      (norm := (push_cast; field [show (n : ℂ) ≠ 0 by exact_mod_cast hn])) hk *
        ((n : ℂ) / Real.pi / I)
  exact ⟨k, hmul⟩

/-- For nonzero `n` and a mode `m` not divisible by `2 * n`, the exponential sum on
the odd Chebyshev–Gauss angles is a geometric sum with a half-step initial phase
and full-step ratio. -/
lemma sum_range_exp_gauss_eq {n : ℕ} {m : ℤ} (hn : n ≠ 0)
    (hm : ¬ (2 * n : ℤ) ∣ m) :
    ∑ i ∈ Finset.range n, exp ((m * (((2 * i + 1 : ℝ) / (2 * n)) * Real.pi)) * I) =
      (exp (m / (2 * n) * Real.pi * I) / (exp (m / n * Real.pi * I) - 1)) * ((-1) ^ m - 1) := by
  -- Multiply by the geometric denominator and rewrite the sum as a geometric series.
  suffices
      (∑ i ∈ Finset.range n, exp ((m * (((2 * i + 1 : ℝ) / (2 * n)) * Real.pi)) * I)) *
          exp (-(m / (2 * n) * Real.pi * I)) * (exp (m / n * Real.pi * I) - 1) =
        (-1) ^ m - 1 by
    rw [Complex.exp_neg] at this
    have hsolve {s a b t : ℂ} (h : s * a⁻¹ * b = t) (ha : a ≠ 0) (hb : b ≠ 0) :
        s = a / b * t := by
      linear_combination (norm := field) h * a / b
    exact hsolve this (Complex.exp_ne_zero _)
      (by simpa using sub_ne_zero.mpr (exp_int_mul_pi_div_ne_one_of_not_dvd hn hm))
  convert! geom_sum_mul (exp (m / n * Real.pi * I)) n using 1
  · -- Normalize each odd-grid point into a geometric progression term.
    simp_rw [Finset.sum_mul]
    congr! 1 with i hi
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hnC : (n : ℂ) ≠ 0 := by
      exact_mod_cast hn
    have harg :
        (m : ℂ) * ((((2 * i + 1 : ℂ) / (2 * n)) * Real.pi)) * I +
            -(m / (2 * n) * Real.pi * I) =
          (i : ℂ) * (m / n * Real.pi * I) := by
      field_simp [hnC]
      ring
    simp [harg]
  · -- The endpoint term is `exp (m * π * I) = (-1)^m`.
    rw [← Complex.exp_nat_mul,
      show (n * (m / n * Real.pi * I)) = m * (Real.pi * I) by
        field [show (n : ℂ) ≠ 0 by exact_mod_cast hn],
      Complex.exp_int_mul, Complex.exp_pi_mul_I]

end Complex

namespace Real

/-- The sum of twice the cosine mode over the odd Chebyshev–Gauss angles indexed
by `Fin n` vanishes if the mode is not divisible by `2 * n`. -/
lemma sum_fin_two_mul_cos_gauss_eq_zero (n : ℕ) (m : ℤ)
    (hm : ¬ (2 * n : ℤ) ∣ m) :
    ∑ i : Fin n,
      2 * Real.cos ((m : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) = 0 := by
  rw [← Finset.mul_sum]
  have hsum := Polynomial.Chebyshev.sum_eval_T_gauss_eq_zero_of_not_dvd n m hm
  rw [show (∑ i : Fin n, Real.cos ((m : ℝ) * ((2 * (i : ℝ) + 1) / (2 * n) * Real.pi))) = 0 by
    simpa only [Polynomial.Chebyshev.T_real_cos] using hsum, mul_zero]

/-- The sum of twice the cosine mode over the odd Chebyshev–Gauss angles indexed
by `Finset.range n` vanishes if the mode is not divisible by `2 * n`. -/
lemma sum_range_two_mul_cos_gauss_eq_zero (n : ℕ) (m : ℤ)
    (hm : ¬ (2 * n : ℤ) ∣ m) :
    ∑ i ∈ Finset.range n,
      2 * Real.cos ((m : ℝ) * ((((2 * i + 1 : ℝ) / (2 * n)) * Real.pi))) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range
    (f := fun i : ℕ ↦ 2 * Real.cos ((m : ℝ) * ((2 * (i : ℝ) + 1) / (2 * n) * Real.pi)))]
  exact sum_fin_two_mul_cos_gauss_eq_zero n m hm

/-- On a nonempty odd Chebyshev–Gauss grid, the unweighted inner product of two
cosine modes indexed by `Fin n` is zero off the diagonal, `n` for the constant
mode, and `n / 2` for the other diagonal entries. -/
lemma sum_cos_mul_cos_gauss (n : ℕ) (hn : n ≠ 0) (j k : Fin n) :
    ∑ i : Fin n,
      Real.cos ((j : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) *
        Real.cos ((k : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) =
      if j = k then if j.1 = 0 then (n : ℝ) else (n : ℝ) / 2 else 0 := by
  simpa [Polynomial.Chebyshev.T_real_cos] using
    Polynomial.Chebyshev.sum_eval_T_mul_eval_T_gauss n hn j k

end Real
