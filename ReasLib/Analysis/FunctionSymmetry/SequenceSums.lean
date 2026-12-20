/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import ReasLib.Analysis.FunctionSymmetry.CoordinatePermutation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Symmetry of sequence sums and means

Permuting the first `k` entries of a sequence in an additive commutative monoid
preserves every prefix sum of length at least `k`. A real arithmetic mean is
therefore invariant under permutations within its own prefix, and swapping an
entry with one outside that prefix can change the mean.

Every finite prefix permutation preserves the limsup of the arithmetic means
and the extended nonnegative sum of the absolute values of the entries.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open scoped BigOperators ENNReal

/-- In an additive commutative monoid, permuting a prefix of length `k ≤ N` leaves the sum of the
first `N` entries unchanged. -/
theorem sum_fin_permutePrefix_of_le {A : Type*} [AddCommMonoid A] {k N : ℕ}
    (ρ : Equiv.Perm (Fin k)) (x : ℕ → A) (hkN : k ≤ N) :
    (∑ i : Fin N, permutePrefix k ρ x i) = ∑ i : Fin N, x i := by
  have hprefix :
      (∑ j ∈ Finset.range k, permutePrefix k ρ x j) = ∑ j ∈ Finset.range k, x j := by
    rw [← Fin.sum_univ_eq_sum_range (permutePrefix k ρ x), ← Fin.sum_univ_eq_sum_range x]
    calc
      (∑ j : Fin k, permutePrefix k ρ x j) = ∑ j : Fin k, x (ρ j) := by
        simp only [permutePrefix_eval_fin]
      _ = ∑ j : Fin k, x j := Fintype.sum_bijective ρ ρ.bijective _ _ (fun _ ↦ rfl)
  have htail :
      (∑ j ∈ Finset.Ico k N, permutePrefix k ρ x j) = ∑ j ∈ Finset.Ico k N, x j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact permutePrefix_eval_tail ρ x (Finset.mem_Ico.mp hj).1
  rw [Fin.sum_univ_eq_sum_range (permutePrefix k ρ x), Fin.sum_univ_eq_sum_range x,
    ← Finset.sum_range_add_sum_Ico (permutePrefix k ρ x) hkN,
    ← Finset.sum_range_add_sum_Ico x hkN, hprefix, htail]

/-- The arithmetic mean of the first `N` real entries is unchanged by permuting the first `k`
entries when `k ≤ N` and `N` is positive. -/
theorem arithmeticMean_permutePrefix_of_le {k : ℕ} (ρ : Equiv.Perm (Fin k)) (x : ℕ → ℝ)
    (N : ℕ+) (hkN : k ≤ (N : ℕ)) :
    (∑ i : Fin (N : ℕ), permutePrefix k ρ x i) / (N : ℝ) =
      (∑ i : Fin (N : ℕ), x i) / (N : ℝ) :=
  congrArg (fun t : ℝ ↦ t / (N : ℝ)) (sum_fin_permutePrefix_of_le ρ x hkN)

/-- The arithmetic mean of the first `n` real entries is `n`-symmetric for positive `n`. -/
theorem arithmeticMean_isNSymmetric (n : ℕ+) :
    IsNSymmetricSequenceMap (n : ℕ)
      (fun x : ℕ → ℝ ↦ (∑ i : Fin (n : ℕ), x i) / (n : ℝ)) := by
  intro ρ x
  exact arithmeticMean_permutePrefix_of_le ρ x n le_rfl

/-- For positive lengths `n < m`, the arithmetic mean of the first `n` real entries fails to be
`m`-symmetric. -/
theorem arithmeticMean_not_isNSymmetric_of_lt {n m : ℕ+} (hnm : n < m) :
    ¬ IsNSymmetricSequenceMap (m : ℕ)
      (fun x : ℕ → ℝ ↦ (∑ i : Fin (n : ℕ), x i) / (n : ℝ)) := by
  intro hsym
  let witness : Fin (m : ℕ) := ⟨n, hnm⟩
  let ρ : Equiv.Perm (Fin (m : ℕ)) := Equiv.swap 0 witness
  let x : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  have horig : ((∑ i : Fin (n : ℕ), x i) / (n : ℝ)) = 1 / (n : ℝ) := by
    -- The original window sees the one nonzero entry.
    have hsum : (∑ i : Fin (n : ℕ), x i) = 1 := by
      rw [Fintype.sum_eq_single (0 : Fin (n : ℕ))]
      · simp [x]
      · intro i hi
        have hval : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext (by simpa using h))
        simp [x, hval]
    rw [hsum]
  have hperm : ((∑ i : Fin (n : ℕ), permutePrefix (m : ℕ) ρ x i) / (n : ℝ)) = 0 := by
    -- The swap moves the nonzero entry to index `n`, outside the window.
    have hsum : (∑ i : Fin (n : ℕ), permutePrefix (m : ℕ) ρ x i) = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt_n : i < (n : ℕ) := Finset.mem_range.mp hi
      have hi_lt_m : i < (m : ℕ) := lt_trans hi_lt_n (show (n : ℕ) < (m : ℕ) from hnm)
      let j : Fin (m : ℕ) := ⟨i, hi_lt_m⟩
      change permutePrefix (m : ℕ) ρ x j = 0
      rw [permutePrefix_eval_fin]
      by_cases hi0 : i = 0
      · have hj : j = 0 := Fin.ext (by simpa [j] using hi0)
        rw [hj]
        have hswap : ρ 0 = witness := Equiv.swap_apply_left _ _
        rw [hswap]
        simp [x, witness, Nat.ne_of_gt n.pos]
      · have hj0 : j ≠ 0 := fun h ↦ hi0 (by simpa [j] using congrArg Fin.val h)
        have hjw : j ≠ witness := fun h ↦ (ne_of_lt hi_lt_n) (congrArg Fin.val h)
        have hfixed : ρ j = j := Equiv.swap_apply_of_ne_of_ne hj0 hjw
        rw [hfixed]
        simp [x, j, hi0]
    rw [hsum, zero_div]
  have hn_ne_zero : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt n.pos)
  have hs := hsym ρ x
  change (∑ i : Fin (n : ℕ), permutePrefix (m : ℕ) ρ x i) / (n : ℝ) =
    (∑ i : Fin (n : ℕ), x i) / (n : ℝ) at hs
  rw [hperm, horig] at hs
  exact div_ne_zero one_ne_zero hn_ne_zero hs.symm

/-- The extended-real limsup of the running arithmetic means of a real sequence is invariant under
permuting any finite prefix. -/
theorem limsupArithmeticMean_isSymmetric :
    IsSymmetricSequenceMap
      (fun x : ℕ → ℝ ↦
        Filter.limsup
          (fun n ↦
            (((∑ i : Fin (Nat.succPNat n : ℕ), x i) / (Nat.succPNat n : ℝ)) : EReal))
          Filter.atTop) := by
  intro k ρ x
  have hEventually :
      ∀ᶠ n in Filter.atTop,
        (((∑ i : Fin (Nat.succPNat n : ℕ), permutePrefix k ρ x i) / (Nat.succPNat n : ℝ)) :
            EReal) =
          (((∑ i : Fin (Nat.succPNat n : ℕ), x i) / (Nat.succPNat n : ℝ)) : EReal) := by
    refine Filter.eventually_atTop.2 ⟨k, fun n hn ↦ ?_⟩
    -- Every sufficiently long averaging window contains the moved prefix.
    have hk : k ≤ (Nat.succPNat n : ℕ) := le_trans hn (Nat.le_succ n)
    exact congrArg (fun t : ℝ ↦ (t : EReal))
      (arithmeticMean_permutePrefix_of_le ρ x (Nat.succPNat n) hk)
  exact Filter.limsup_congr hEventually

/-- The sum of the absolute values of a real sequence in `ℝ≥0∞` is invariant under permuting any
finite prefix. -/
theorem absoluteSeries_isSymmetric :
    IsSymmetricSequenceMap (fun x : ℕ → ℝ ↦ ∑' n, ENNReal.ofReal |x n|) := by
  intro n ρ x
  simpa [permutePrefix, Function.comp_apply] using
    ((ρ.extendDomain Fin.equivSubtype).tsum_eq (fun j : ℕ ↦ ENNReal.ofReal |x j|))
