/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Leading digits in a natural-number base

The leading digit of a nonzero natural number `n` in base `p > 1` is the natural
quotient of `n` by the largest power of `p` at most `n`. It equals a digit
`d` with `1 ≤ d < p` exactly when the fractional part of `Real.logb p n`
lies in the half-open interval from `Real.logb p d` to `Real.logb p (d + 1)`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20, for the
  application to the leading digits of powers.
-/

public section

namespace Nat

/-- The leading digit in the base-`p` expansion of `n`, i.e. the unique digit `d` with
`n / p ^ Nat.log p n = d`. -/
@[expose] def leadingDigit (p n : ℕ) : ℕ :=
  n / p ^ Nat.log p n

-- Proof sketch: `p ^ Nat.log p n ≤ n < p ^ (Nat.log p n + 1)`, so dividing by `p ^ Nat.log p n`
-- leaves a quotient strictly smaller than `p`.
/-- For a base `p > 1`, the leading digit of a nonzero natural number is less than `p`. -/
theorem leadingDigit_lt_base {p n : ℕ} (hp : 1 < p) (_hn : n ≠ 0) :
    leadingDigit p n < p := by
  rw [leadingDigit]
  have hkpos : 0 < p ^ Nat.log p n := by
    simpa using (Nat.pow_pos (Nat.zero_lt_of_lt hp) : 0 < p ^ Nat.log p n)
  have hlt : n < p ^ (Nat.log p n).succ := Nat.lt_pow_succ_log_self hp n
  rw [pow_succ'] at hlt
  exact (Nat.div_lt_iff_lt_mul hkpos).2 (by simpa [Nat.mul_comm, Nat.mul_left_comm] using hlt)

/-- For `p > 1` and `n ≠ 0`, the leading digit is the natural quotient of `n` by the
largest power of `p` at most `n`, namely `p ^ Nat.log p n`. -/
theorem leadingDigit_eq_div_pow_log {p n : ℕ} (_hp : 1 < p) (_hn : n ≠ 0) :
    leadingDigit p n = n / p ^ Nat.log p n := by
  rfl

/-- For `p > 1` and `n ≠ 0`, the leading digit equals `d` exactly when the quotient
by `p ^ Nat.log p n` equals `d`. -/
private theorem leadingDigit_eq_iff_div_pow_log_eq {p n d : ℕ}
    (_hp : 1 < p) (_hn : n ≠ 0) :
    leadingDigit p n = d ↔ n / p ^ Nat.log p n = d := by
  rfl

/-- For a base `p > 1`, a nonzero natural `n` has leading digit `1 ≤ d < p`
exactly when the fractional part of its base-`p` logarithm belongs to
`[Real.logb p d, Real.logb p (d + 1))`. -/
theorem leadingDigit_eq_iff_fract_logb_mem_Ico {p n d : ℕ}
    (hp : 1 < p) (hn : n ≠ 0) (hd1 : 1 ≤ d) (_hd_lt : d < p) :
    leadingDigit p n = d ↔
      Int.fract (Real.logb p n) ∈ Set.Ico (Real.logb p d) (Real.logb p (d + 1)) := by
  let k := Nat.log p n
  have hp0 : 0 < (p : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one hp)
  have hp_ne_one : (p : ℝ) ≠ 1 := by
    exact_mod_cast (ne_of_gt hp)
  have hn0 : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hd0 : 0 < (d : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd1)
  have hd1' : 0 < (d + 1 : ℝ) := by positivity
  have hkpow_pos : 0 < p ^ k := Nat.pow_pos (Nat.zero_lt_of_lt hp)
  have hfract : Int.fract (Real.logb p n) = Real.logb p n - k := by
    rw [← Int.self_sub_floor, Real.floor_logb_natCast (show 0 ≤ (n : ℝ) by positivity),
      Int.log_natCast, Int.cast_natCast]
  have hquotient :
      n / p ^ k = d ↔ d * p ^ k ≤ n ∧ n < (d + 1) * p ^ k := by
    constructor
    · intro hdiv
      have hdecomp : n = d * p ^ k + n % p ^ k := by
        simpa [hdiv, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Nat.mod_add_div n (p ^ k)).symm
      have hmod_lt : n % p ^ k < p ^ k := Nat.mod_lt _ hkpow_pos
      constructor
      · rw [hdecomp]
        exact Nat.le_add_right _ _
      · rw [hdecomp]
        have := Nat.add_lt_add_left hmod_lt (d * p ^ k)
        simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    · intro h
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hkpow_pos).2 h.2)
      · exact (Nat.le_div_iff_mul_le hkpow_pos).2 h.1
  rw [leadingDigit_eq_iff_div_pow_log_eq hp hn, hfract, Set.mem_Ico]
  constructor
  · intro h
    have hbounds := hquotient.mp h
    constructor
    · have hpow_le : (p : ℝ) ^ ((k : ℝ) + Real.logb p d) ≤ n := by
        have hcast : (((d * p ^ k : ℕ) : ℝ)) ≤ n := by
          exact_mod_cast hbounds.1
        calc
          (p : ℝ) ^ ((k : ℝ) + Real.logb p d)
              = ((p : ℝ) ^ k) * d := by
                  rw [Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_logb hp0 hp_ne_one hd0]
          _ = (((d * p ^ k : ℕ) : ℝ)) := by
                  norm_num [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]
          _ ≤ n := hcast
      have hlog_le : (k : ℝ) + Real.logb p d ≤ Real.logb p n :=
        (Real.le_logb_iff_rpow_le (b := (p : ℝ)) (by exact_mod_cast hp) hn0).2 hpow_le
      linarith
    · have hlt_rpow : n < (p : ℝ) ^ ((k : ℝ) + Real.logb p (d + 1)) := by
        have hcast : (n : ℝ) < (((d + 1) * p ^ k : ℕ) : ℝ) := by
          exact_mod_cast hbounds.2
        calc
          (n : ℝ) < (((d + 1) * p ^ k : ℕ) : ℝ) := hcast
          _ = ((p : ℝ) ^ k) * (d + 1) := by
                norm_num [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]
          _ = (p : ℝ) ^ ((k : ℝ) + Real.logb p (d + 1)) := by
                rw [Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_logb hp0 hp_ne_one hd1']
      have hlog_lt : Real.logb p n < (k : ℝ) + Real.logb p (d + 1) :=
        (Real.logb_lt_iff_lt_rpow (b := (p : ℝ)) (by exact_mod_cast hp) hn0).2 hlt_rpow
      linarith
  · intro h
    have hlow : (k : ℝ) + Real.logb p d ≤ Real.logb p n := by
      linarith
    have hupp : Real.logb p n < (k : ℝ) + Real.logb p (d + 1) := by
      linarith
    have hnat_low : d * p ^ k ≤ n := by
      have hpow_le : (p : ℝ) ^ ((k : ℝ) + Real.logb p d) ≤ n :=
        (Real.le_logb_iff_rpow_le (b := (p : ℝ)) (by exact_mod_cast hp) hn0).1 hlow
      have hrewrite :
          (p : ℝ) ^ ((k : ℝ) + Real.logb p d) = (((d * p ^ k : ℕ) : ℝ)) := by
        rw [Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_logb hp0 hp_ne_one hd0]
        norm_num [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]
      have hcast : (((d * p ^ k : ℕ) : ℝ)) ≤ n := by
        simpa [hrewrite] using hpow_le
      exact_mod_cast hcast
    have hnat_upp : n < (d + 1) * p ^ k := by
      have hpow_lt : n < (p : ℝ) ^ ((k : ℝ) + Real.logb p (d + 1)) :=
        (Real.logb_lt_iff_lt_rpow (b := (p : ℝ)) (by exact_mod_cast hp) hn0).1 hupp
      have hrewrite :
          (p : ℝ) ^ ((k : ℝ) + Real.logb p (d + 1)) = ((((d + 1) * p ^ k : ℕ) : ℝ)) := by
        rw [Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_logb hp0 hp_ne_one hd1']
        norm_num [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc]
      have hcast : (n : ℝ) < ((((d + 1) * p ^ k : ℕ) : ℝ)) := by
        simpa [hrewrite] using hpow_lt
      exact_mod_cast hcast
    exact hquotient.mpr ⟨hnat_low, hnat_upp⟩

end Nat
