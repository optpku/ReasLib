/-
Integration reference: https://github.com/ahhwuhu/zeta_3_irrational
Project repository: https://github.com/optpku/ReasLib
-/

/-
The least common multiple results for the irrationality of ζ(3) originate
in the formal proof by Junqi Liu and Jujian Zhang.
-/
import Mathlib.NumberTheory.Chebyshev

/-!
# Least common multiples as common denominators

Prime factors and powers commute with finite least common multiples under
their natural hypotheses. For the interval of integers from 1 to n we use
Mathlib's `Nat.lcmUpto`, the same quantity that occurs in Chebyshev's ψ.
-/

open Finset

theorem Finset.primeFactors_lcm {ι : Type*} {f : ι → ℕ} {s : Finset ι}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (s.lcm f).primeFactors = s.sup fun i ↦ (f i).primeFactors := by
  ext p
  simp only [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_lcm hf,
    ne_eq, sup_eq_zero, not_forall, exists_prop, mem_sup]

theorem Nat.primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a.lcm b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [← support_factorization, Finsupp.mem_support_iff, factorization_lcm ha hb,
    Finsupp.sup_apply, mem_union]
  omega

theorem Nat.lcm_pow (a b k : ℕ) : (a.lcm b) ^ k = (a ^ k).lcm (b ^ k) := by
  by_cases hk : k = 0
  · simp [hk]
  by_cases ha : a = 0
  · simp [ha, hk]
  by_cases hb : b = 0
  · simp [hb, hk]
  refine eq_of_factorization_eq (pow_ne_zero _ (lcm_ne_zero ha hb))
    (lcm_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) fun p ↦ ?_
  rw [factorization_lcm (pow_ne_zero _ ha) (pow_ne_zero _ hb)]
  simp only [factorization_pow, factorization_lcm ha hb, Finsupp.sup_apply, Finsupp.smul_apply,
    nsmul_eq_mul]
  exact mul_max_of_nonneg _ _ (zero_le k)

theorem Finset.lcm_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (s.lcm f) ^ k = s.lcm fun i ↦ (f i) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t h ih => rw [lcm_insert, lcm_insert, ← ih, lcm_eq_nat_lcm, lcm_eq_nat_lcm,
      Nat.lcm_pow]

namespace Nat

theorem lcmUpto_succ (n : ℕ) :
    lcmUpto (n+1) = (n+1).lcm (lcmUpto n) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext m
    simp only [mem_Icc, mem_insert]
    omega
  rw [lcmUpto, h, lcm_insert]
  rfl

theorem dvd_lcmUpto {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : m ∣ lcmUpto n :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hm, hmn⟩)

theorem lcmUpto_dvd_lcmUpto {m n : ℕ} (h : m ≤ n) : lcmUpto m ∣ lcmUpto n :=
  lcm_mono (f := id) (Icc_subset_Icc_right h)

theorem lcmUpto_le_pow_primeCounting (n : ℕ) : lcmUpto n ≤ n ^ n.primeCounting := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lcmUpto]
  rw [lcmUpto_eq_prod_pow_log, ← primesLE_card_eq_primeCounting]
  exact prod_le_pow_card _ _ _ fun p _ ↦ pow_log_le_self p hn

end Nat

/-- A power comparison for the common denominator is exactly a linear ψ bound. -/
theorem Nat.lcmUpto_pow_le_iff {a : ℝ} (ha : 0 < a) (q n : ℕ) :
    (lcmUpto n : ℝ) ^ q ≤ a ^ n ↔ q * Chebyshev.psi n ≤ n * Real.log a := by
  rw [← Real.log_le_log_iff (pow_pos (Nat.cast_pos.mpr (lcmUpto_pos n)) q) (pow_pos ha n),
    Real.log_pow, Real.log_pow, Chebyshev.psi_eq_log_lcmUpto]
