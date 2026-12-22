/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.ENat.BigOperators

/-!
# Prefix sums with an extended natural count

`ENat.prefixSum` accumulates natural-valued costs up to a count. A finite count
gives the ordinary sum over the corresponding initial segment of natural numbers.
An infinite count gives infinity even if every cost vanishes. If every cost is at
most a positive budget, the prefix sum is at most the count times that budget.
-/

public section

open scoped BigOperators

namespace ENat

/- From the NR-LALM restart estimates in https://github.com/optpku/ReasBook. -/
/-- For a finite count the fallback value of `untopD` is immaterial. -/
theorem untopD_eq_untop (a : ℕ∞) (d : ℕ) (ha : a ≠ ⊤) :
    a.untopD d = a.untop ha := by
  cases a using ENat.recTopCoe with
  | top => exact False.elim (ha rfl)
  | coe k => rfl

/-- Sum of the natural costs at indices below a finite extended-natural count.
An infinite count gives `⊤`, including when every cost is zero. -/
@[expose] noncomputable def prefixSum (count : ℕ∞) (cost : ℕ → ℕ) : ℕ∞ :=
  if hcount : count = ⊤ then ⊤
  else (∑ i ∈ Finset.range (count.untop hcount), cost i : ℕ)

/-- At a finite count, the prefix sum is the coerced natural sum below that count. -/
theorem prefixSum_eq_sum (count : ℕ∞) (cost : ℕ → ℕ) (hcount : count ≠ ⊤) :
    prefixSum count cost = (∑ i ∈ Finset.range (count.untop hcount), cost i : ℕ) := by
  simp only [prefixSum, hcount, ↓reduceDIte]

/-- An infinite count gives an infinite prefix sum for every cost sequence. -/
theorem prefixSum_eq_top (count : ℕ∞) (cost : ℕ → ℕ) (hcount : count = ⊤) :
    prefixSum count cost = ⊤ := by
  simp only [prefixSum, hcount, ↓reduceDIte]

/-- A positive uniform budget bounds the prefix sum by the count times the budget. -/
theorem prefixSum_le_mul (count : ℕ∞) (cost : ℕ → ℕ) (budget : ℕ)
    (hbudget : 0 < budget) (hcost : ∀ i, cost i ≤ budget) :
    prefixSum count cost ≤ count * budget := by
  -- The infinite case is absorbing; the finite case is a bounded finite sum.
  cases count using ENat.recTopCoe with
  | top =>
      have hbudgetNe : (budget : ℕ∞) ≠ 0 := by exact_mod_cast hbudget.ne'
      simp only [prefixSum, ↓reduceDIte, ENat.top_mul', hbudgetNe, ite_false,
        le_rfl]
  | coe count =>
      have hsum :
        ∑ i ∈ Finset.range count, cost i ≤
            count * budget := by
        calc
          ∑ i ∈ Finset.range count, cost i ≤
              ∑ _i ∈ Finset.range count, budget :=
            Finset.sum_le_sum fun i _hi ↦ hcost i
          _ = count * budget := by
            simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      simp only [prefixSum, natCast_ne_top, ↓reduceDIte]
      exact_mod_cast hsum

end ENat

end
