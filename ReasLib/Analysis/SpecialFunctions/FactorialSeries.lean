/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Prefix and tail estimates for reciprocal factorials

The tail of the reciprocal-factorial series after index `n` is
bounded by a geometric series of ratio one half. This gives a tail
bound of `2 / (n + 1)!` and, for `n ≥ 3`, a strict bound by
`1 / n!`.

Multiplication by `n!` makes the prefix sum through `n` a natural
number and puts the remaining tail strictly between zero and one when
`n ≥ 3`.

## References

* Terence Tao, *Analysis II*, Chapter 4, Section 4.5.
-/

public section

open scoped Topology

/-- Each reciprocal factorial in a shifted tail is bounded by a geometric term of ratio one half. -/
public lemma Real.inv_factorial_add_le_geometric
    (n k : ℕ) :
    (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)
      ≤ ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
  have hNat : (n + 1).factorial * 2 ^ k ≤ (n + (k + 1)).factorial := by
    have hpow : 2 ^ k ≤ (n + 2) ^ k := by
      exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) k
    calc
      (n + 1).factorial * 2 ^ k ≤ (n + 1).factorial * (n + 2) ^ k :=
        Nat.mul_le_mul_left _ hpow
      _ ≤ (n + 1 + k).factorial := by
        simpa [Nat.add_assoc] using (Nat.factorial_mul_pow_le_factorial (m := n + 1) (n := k))
      _ = (n + (k + 1)).factorial := by
        simp [Nat.add_comm, Nat.add_left_comm]
  have hCast : (((n + 1).factorial : ℝ) * (2 : ℝ) ^ k)
      ≤ ((n + (k + 1)).factorial : ℝ) := by
    exact_mod_cast hNat
  have hpos : 0 < (((n + 1).factorial : ℝ) * (2 : ℝ) ^ k) := by
    positivity
  have hdiv : (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)
      ≤ (1 : ℝ) / (((n + 1).factorial : ℝ) * (2 : ℝ) ^ k) := by
    exact one_div_le_one_div_of_le hpos hCast
  have hrewrite :
      (1 : ℝ) / (((n + 1).factorial : ℝ) * (2 : ℝ) ^ k)
        = ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
    calc
      (1 : ℝ) / (((n + 1).factorial : ℝ) * (2 : ℝ) ^ k)
          = (1 : ℝ) / ((n + 1).factorial : ℝ) * (1 / ((2 : ℝ) ^ k)) := by
              simp [mul_comm]
      _ = ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
            simp [one_div, inv_pow]
  exact hdiv.trans (le_of_eq hrewrite)

/-- The reciprocal-factorial tail beginning after n is at most two divided by (n + 1)!. -/
public lemma Real.tsum_factorial_tail_le_two_div_factorial_succ
    (n : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ))
      ≤ (2 : ℝ) / ((n + 1).factorial : ℝ) := by
  let f : ℕ → ℝ := fun k => (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)
  let g : ℕ → ℝ := fun k => ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k)
  have hf : Summable f := by
    simpa [f] using by
      have hsum : Summable (fun j : ℕ => (1 : ℝ) / (j.factorial : ℝ)) := by
        simpa using (Real.summable_pow_div_factorial (1 : ℝ))
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (summable_nat_add_iff (n + 1)).2 hsum
  have hg : Summable g := by
    simpa [g] using (summable_geometric_two.mul_left ((1 : ℝ) / ((n + 1).factorial : ℝ)))
  have hfg : ∀ k : ℕ, f k ≤ g k := by
    intro k
    simpa [f, g] using Real.inv_factorial_add_le_geometric n k
  have hle : (∑' k : ℕ, f k) ≤ ∑' k : ℕ, g k := by
    exact Summable.tsum_le_tsum hfg hf hg
  have hgeomMul :
      (∑' k : ℕ, ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k))
        = ((1 : ℝ) / ((n + 1).factorial : ℝ)) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
    simpa using
      (tsum_mul_left :
        (∑' k : ℕ, ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k))
          = ((1 : ℝ) / ((n + 1).factorial : ℝ)) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k))
  have hgeomEval : (∑' k : ℕ, g k) = (2 : ℝ) / ((n + 1).factorial : ℝ) := by
    calc
      (∑' k : ℕ, g k)
          = (∑' k : ℕ, ((1 : ℝ) / ((n + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k)) := by
              rfl
      _ = ((1 : ℝ) / ((n + 1).factorial : ℝ)) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := hgeomMul
      _ = ((1 : ℝ) / ((n + 1).factorial : ℝ)) * 2 := by rw [tsum_geometric_two]
      _ = (2 : ℝ) / ((n + 1).factorial : ℝ) := by ring
  exact hle.trans_eq hgeomEval

/-- For n at least three, two divided by (n + 1)! is strictly less than the reciprocal of n!. -/
public lemma Real.two_div_factorial_succ_lt_inv_factorial
    (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℝ) / ((n + 1).factorial : ℝ) < (1 : ℝ) / (n.factorial : ℝ) := by
  have hnReal : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hdenPos : (0 : ℝ) < n + 1 := by positivity
  have hnum_lt_den : (2 : ℝ) < n + 1 := by linarith
  have hlt : (2 : ℝ) / (n + 1 : ℝ) < 1 := (div_lt_one hdenPos).2 hnum_lt_den
  have hInvPos : 0 < (1 : ℝ) / (n.factorial : ℝ) := by positivity
  have hmul :
      ((2 : ℝ) / (n + 1 : ℝ)) * ((1 : ℝ) / (n.factorial : ℝ))
        < (1 : ℝ) * ((1 : ℝ) / (n.factorial : ℝ)) :=
    mul_lt_mul_of_pos_right hlt hInvPos
  have hdecomp :
      (2 : ℝ) / ((n + 1).factorial : ℝ)
        = ((2 : ℝ) / (n + 1 : ℝ)) * ((1 : ℝ) / (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    norm_num [Nat.cast_add]
  calc
    (2 : ℝ) / ((n + 1).factorial : ℝ)
        = ((2 : ℝ) / (n + 1 : ℝ)) * ((1 : ℝ) / (n.factorial : ℝ)) := hdecomp
    _ < (1 : ℝ) * ((1 : ℝ) / (n.factorial : ℝ)) := hmul
    _ = (1 : ℝ) / (n.factorial : ℝ) := by ring

/-- For n at least three, the reciprocal-factorial tail is positive and strictly less than the reciprocal of n!. -/
public theorem Real.factorial_tail_sum_pos_and_lt_inv_factorial
    (n : ℕ) (hn : 3 ≤ n) :
    0 < ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) ∧
      (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < (1 : ℝ) / (n.factorial : ℝ) := by
  have hSummable :
      Summable (fun k : ℕ => (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) :=
    by
      have hsum : Summable (fun j : ℕ => (1 : ℝ) / (j.factorial : ℝ)) := by
        simpa using (Real.summable_pow_div_factorial (1 : ℝ))
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (summable_nat_add_iff (n + 1)).2 hsum
  have hNonneg :
      ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) := by
    intro k
    positivity
  have hTerm0Pos : 0 < (1 : ℝ) / ((n + (0 + 1)).factorial : ℝ) := by
    positivity
  have hTerm0Pos' : 0 < (1 : ℝ) / ((n + (0 + 1)).factorial : ℝ) := by
    simpa using hTerm0Pos
  have hPos :
      0 < ∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ) := by
    exact Summable.tsum_pos hSummable hNonneg 0 hTerm0Pos'
  have hLe :
      (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ))
        ≤ (2 : ℝ) / ((n + 1).factorial : ℝ) :=
    Real.tsum_factorial_tail_le_two_div_factorial_succ n
  have hLtBridge :
      (2 : ℝ) / ((n + 1).factorial : ℝ) < (1 : ℝ) / (n.factorial : ℝ) :=
    Real.two_div_factorial_succ_lt_inv_factorial n hn
  have hUpper :
      (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < (1 : ℝ) / (n.factorial : ℝ) :=
    lt_of_le_of_lt hLe hLtBridge
  exact ⟨hPos, hUpper⟩

/-- Multiplying the reciprocal-factorial prefix through n by n! gives a natural-number cast. -/
public lemma Real.factorial_mul_sum_inv_factorial_isNatCast
    (n : ℕ) :
    ∃ A : ℕ,
      (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i.factorial : ℝ)) = (A : ℝ) := by
  refine ⟨(∑ i ∈ Finset.range (n + 1), n.factorial / i.factorial), ?_⟩
  calc
    (n.factorial : ℝ) * (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i.factorial : ℝ))
        = ∑ i ∈ Finset.range (n + 1), (n.factorial : ℝ) * ((1 : ℝ) / (i.factorial : ℝ)) := by
            rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), (((n.factorial / i.factorial : ℕ)) : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hdiv : i.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hi_le
          have hfac_ne : ((i.factorial : ℝ) ≠ 0) := by positivity
          calc
            (n.factorial : ℝ) * ((1 : ℝ) / (i.factorial : ℝ))
                = (n.factorial : ℝ) / (i.factorial : ℝ) := by simp [div_eq_mul_inv]
            _ = (((n.factorial / i.factorial : ℕ)) : ℝ) := by
                symm
                exact Nat.cast_div hdiv hfac_ne
    _ = ((∑ i ∈ Finset.range (n + 1), n.factorial / i.factorial : ℕ) : ℝ) := by
          simpa using (Nat.cast_sum (Finset.range (n + 1)) (fun i => n.factorial / i.factorial)).symm

/-- For n at least three, multiplying the reciprocal-factorial tail by n! gives a number strictly between zero and one. -/
public lemma Real.factorial_mul_tsum_tail_pos_and_lt_one
    (n : ℕ) (hn : 3 ≤ n) :
    0 < (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) ∧
      (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < 1 := by
  have hTail := Real.factorial_tail_sum_pos_and_lt_inv_factorial n hn
  rcases hTail with ⟨hTailPos, hTailLt⟩
  have hFacPos : 0 < (n.factorial : ℝ) := by positivity
  have hLeft :
      0 < (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) := by
    exact mul_pos hFacPos hTailPos
  have hRightMul :
      (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ))
        < (n.factorial : ℝ) * ((1 : ℝ) / (n.factorial : ℝ)) := by
    exact mul_lt_mul_of_pos_left hTailLt hFacPos
  have hFacNe : (n.factorial : ℝ) ≠ 0 := by positivity
  have hCancel : (n.factorial : ℝ) * ((1 : ℝ) / (n.factorial : ℝ)) = 1 := by
    field_simp [hFacNe]
  have hRight :
      (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ)) < 1 := by
    calc
      (n.factorial : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((n + (k + 1)).factorial : ℝ))
          < (n.factorial : ℝ) * ((1 : ℝ) / (n.factorial : ℝ)) := hRightMul
      _ = 1 := hCancel
  exact ⟨hLeft, hRight⟩
