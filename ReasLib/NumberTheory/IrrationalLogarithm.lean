/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Irrational logarithms in squarefree bases

If `p` is squarefree and `2 ≤ q < p`, then the base-`p` logarithm of `q` is
irrational. A positive rational logarithm would give a common power of `p` and
`q`. Comparing valuations at a prime divisor of `p`, whose exponent in `p`
is one, forces the logarithm to be an integer, contradicting its location in
`(0, 1)`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20, for the
  application to the leading digits of powers.
-/

public section

namespace Nat

/-- The logarithmic step `Real.logb p q` is irrational when `p` is
squarefree and `2 ≤ q < p`. -/
theorem irrational_logb_of_squarefree {p q : ℕ}
    (hpSq : Squarefree p) (hq2 : 2 ≤ q) (hq_lt : q < p) :
    Irrational (Real.logb p q) := by
  have hp : 1 < p := lt_trans hq2 hq_lt
  have hp0 : 0 < (p : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one hp)
  have hp_ne_one : (p : ℝ) ≠ 1 := by
    exact_mod_cast (ne_of_gt hp)
  have hq0 : 0 < (q : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one hq2)
  have hlog_pos : 0 < Real.logb p q := Real.logb_pos (by exact_mod_cast hp) (by exact_mod_cast hq2)
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hr_pos : 0 < (r : ℝ) := by simpa [hr] using hlog_pos
  have hr_pos_rat : 0 < r := by exact_mod_cast hr_pos
  have hnum_nonneg : 0 ≤ r.num := by
    exact le_of_lt (Rat.num_pos.mpr hr_pos_rat)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnum_nonneg
  have hm_pos : 0 < m := by
    have hm_pos_int : (0 : ℤ) < (m : ℤ) := by
      simpa [hm] using (Rat.num_pos.mpr hr_pos_rat)
    exact Int.ofNat_lt.mp hm_pos_int
  have hr' : Real.logb p q = (m : ℝ) / r.den := by
    calc
      Real.logb p q = (r : ℝ) := by simpa using hr.symm
      _ = (r.num : ℝ) / r.den := by rw [Rat.cast_def]
      _ = (m : ℝ) / r.den := by rw [hm, Int.cast_natCast]
  have hq_eq : (p : ℝ) ^ ((m : ℝ) / r.den) = q := by
    rw [← Real.logb_eq_iff_rpow_eq hp0 hp_ne_one hq0]
    exact hr'
  have hden0 : (r.den : ℝ) ≠ 0 := by
    exact_mod_cast (Rat.den_nz r)
  have hpow_nat : q ^ r.den = p ^ m := by
    have hpow_real : (q : ℝ) ^ r.den = (p : ℝ) ^ m := by
      calc
        (q : ℝ) ^ r.den = ((p : ℝ) ^ ((m : ℝ) / r.den)) ^ r.den := by rw [hq_eq.symm]
        _ = (p : ℝ) ^ (((m : ℝ) / r.den) * r.den) := by
              rw [← Real.rpow_mul_natCast hp0.le]
        _ = (p : ℝ) ^ (m : ℝ) := by
              congr 1
              rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hden0, mul_one]
        _ = (p : ℝ) ^ m := by rw [Real.rpow_natCast]
    exact_mod_cast hpow_real
  obtain ⟨s, hsprime, hsdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hp)
  have hsfac : p.factorization s = 1 :=
    Nat.factorization_eq_one_of_squarefree hpSq hsprime hsdvd
  have hfac : r.den * q.factorization s = m * p.factorization s := by
    simpa [Nat.factorization_pow, nsmul_eq_mul] using
      congrArg (fun t : ℕ => t.factorization s) hpow_nat
  have hden_dvd_m : r.den ∣ m := by
    refine ⟨q.factorization s, ?_⟩
    simpa [hsfac, mul_comm, mul_left_comm, mul_assoc] using hfac.symm
  have hcop : m.Coprime r.den := by
    simpa [hm, Int.natAbs_natCast] using r.reduced
  have hden_eq_one : r.den = 1 := by
    exact Nat.eq_one_of_dvd_coprimes hcop hden_dvd_m (dvd_rfl : r.den ∣ r.den)
  have hq_eq_nat : q = p ^ m := by
    simpa [hden_eq_one] using hpow_nat
  have hp_le_q : p ≤ q := by
    rw [hq_eq_nat]
    cases m with
    | zero =>
        exact (Nat.not_lt_zero _ hm_pos).elim
    | succ m =>
        rw [pow_succ]
        simpa [Nat.mul_comm] using
          Nat.le_mul_of_pos_right p (by simpa using
            (Nat.pow_pos (Nat.zero_lt_of_lt hp) : 0 < p ^ m))
  exact (Nat.not_le_of_gt hq_lt) hp_le_q

end Nat
