/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Primes in intervals

A prime belongs to the half-open interval $(x,x+h]$ exactly when the
summatory function of any strictly positive weight on the primes increases.
This applies equally to the prime counting function and Chebyshev's theta.
-/

@[expose] public section

open Finset Nat
open scoped Chebyshev

noncomputable abbrev nth_prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

noncomputable abbrev nth_prime' (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

noncomputable abbrev nth_prime_gap (n : ℕ) : ℕ :=
  nth_prime (n + 1) - nth_prime n

def HasPrimeInInterval (x h : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p ≤ x + h

noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊

namespace HasPrimeInInterval

/-- Strict increase detects a prime for *any* weight positive on primes.
The endpoints and width can have either sign. -/
theorem iff_sum_lt (x h : ℝ) {w : ℕ → ℝ} (hw : ∀ p : ℕ, p.Prime → 0 < w p) :
    HasPrimeInInterval x h ↔
      ∑ p ∈ primesLE ⌊x⌋₊, w p < ∑ p ∈ primesLE ⌊x + h⌋₊, w p := by
  constructor
  · rintro ⟨p, hp, hx, hy⟩
    exact sum_lt_sum_of_subset (primesLE_mono (floor_mono (hx.le.trans hy)))
      (mem_primesLE.mpr ⟨le_floor hy, hp⟩)
      (fun ha ↦ (floor_lt' hp.ne_zero |>.mpr hx).not_ge (le_of_mem_primesLE ha))
      (hw p hp) fun q hq _ ↦ (hw q (prime_of_mem_primesLE hq)).le
  · intro hs
    by_contra hn
    refine hs.not_ge (sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦
      (hw p (prime_of_mem_primesLE hp)).le)
    intro p hp
    obtain ⟨hy, hprime⟩ := mem_primesLE.mp hp
    refine mem_primesLE.mpr ⟨le_of_not_gt fun hx ↦ hn ⟨p, hprime, ?_, ?_⟩, hprime⟩
    · exact (floor_lt' hprime.ne_zero).mp hx
    · exact (le_floor_iff' hprime.ne_zero).mp hy

theorem iff_pi_lt (x h : ℝ) : HasPrimeInInterval x h ↔ pi x < pi (x + h) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, primesLE_card_eq_primeCounting] using!
    iff_sum_lt x h (w := fun _ ↦ 1) (fun _ _ ↦ one_pos)

theorem iff_theta_lt (x h : ℝ) : HasPrimeInInterval x h ↔ θ x < θ (x + h) := by
  simp_rw [Chebyshev.theta_eq_sum_primesLE]
  exact iff_sum_lt x h (fun _ hp ↦ hp.log_pos)

end HasPrimeInInterval

/-- Locate a real endpoint between consecutive primes. -/
theorem exists_nth_prime_le_lt {x : ℝ} (hx : 2 ≤ x) :
    ∃ n : ℕ, (nth_prime n : ℝ) ≤ x ∧ x < nth_prime (n + 1) := by
  let k := count Nat.Prime (⌊x⌋₊ + 1)
  have h₂ : 2 ≤ ⌊x⌋₊ := le_floor hx
  have hk : 0 < k := (lt_nth_iff_count_lt infinite_setOfPred_prime).mpr
    (by rw [nth_prime_zero_eq_two]; omega)
  refine ⟨k - 1, ?_, ?_⟩
  · exact (le_floor_iff' (prime_nth_prime _).ne_zero).mp
      (Nat.lt_succ_iff.mp (nth_lt_of_lt_count (by show k - 1 < k; omega)))
  · rw [Nat.sub_add_cancel hk]
    exact (floor_lt' (prime_nth_prime _).ne_zero).mp
      (le_nth_count infinite_setOfPred_prime _)

namespace HasPrimeInInterval

theorem iff_next_le {x h : ℝ} {n : ℕ} (hl : (nth_prime n : ℝ) ≤ x)
    (hr : x < nth_prime (n + 1)) :
    HasPrimeInInterval x h ↔ (nth_prime (n + 1) : ℝ) ≤ x + h := by
  constructor
  · rintro ⟨p, hp, hx, hy⟩
    exact (Nat.cast_le.mpr ((nth_add_one_le_iff infinite_setOfPred_prime hp).mpr
      (Nat.cast_lt.mp (hl.trans_lt hx)))).trans hy
  · exact fun he ↦ ⟨_, prime_nth_prime _, hr, he⟩

theorem iff_gap_le (n : ℕ) (h : ℝ) :
    HasPrimeInInterval (nth_prime n) h ↔ (nth_prime_gap n : ℝ) ≤ h := by
  have hlt : nth_prime n < nth_prime (n + 1) :=
    (nth_lt_nth infinite_setOfPred_prime).mpr (lt_succ_self _)
  rw [iff_next_le le_rfl (Nat.cast_lt.mpr hlt), nth_prime_gap, Nat.cast_sub hlt.le]
  exact (sub_le_iff_le_add'.symm)

end HasPrimeInInterval
