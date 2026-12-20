/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Monomials on nonnegative coordinates

Substituting monomials times units into a monomial gives weighted sums
of the exponent vectors. A coordinate pinned to zero forces the resulting
product to vanish when its weight is nonzero.

A coordinatewise lower exponent vector gives a common monomial factor
and residual exponents. The factorization extends to regular expansions
even where the common factor vanishes. At the origin a residual monomial
equals one exactly when its exponent vector is zero, and otherwise vanishes.
-/

public section

open Classical

namespace Real

/-- Substitution of monomials times units into another
monomial adds the weighted exponent vectors. Pinned coordinates kill the
monomial only when they occur with nonzero exponent. -/
lemma prod_rpow_pinned_monomial_mul {ι η : Type*} [Fintype ι] [Fintype η]
    (pinned : η → Bool) {x : ι → ℝ} (hx : 0 ≤ x) {exponent : η → ι → ℝ}
    (he : ∀ i, 0 ≤ exponent i) {weight : η → ℝ} (hw : 0 ≤ weight)
    {unit : η → ℝ} (hu : 0 ≤ unit) :
    (∏ i, (if pinned i then 0 else (∏ j, x j ^ exponent i j) * unit i) ^ weight i) =
      if ∃ i, pinned i = true ∧ weight i ≠ 0 then 0 else
        (∏ j, x j ^ (∑ i, exponent i j * weight i)) * ∏ i, unit i ^ weight i := by
  classical
  split_ifs with hKill
  · -- A single pinned coordinate of positive weight makes the product zero.
    obtain ⟨i, hi, hwi⟩ := hKill
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ite_eq_left hi, Real.zero_rpow hwi]
  · -- Every pinned coordinate has weight zero, so it can be treated as live.
    have hRemove (i : η) :
        (if pinned i then 0 else (∏ j, x j ^ exponent i j) * unit i) ^ weight i =
          ((∏ j, x j ^ exponent i j) * unit i) ^ weight i := by
      by_cases hi : pinned i = true
      · have hz : weight i = 0 := not_ne_iff.mp (fun hn ↦ hKill ⟨i, hi, hn⟩)
        simp only [hz, Real.rpow_zero]
      · rw [ite_eq_right hi]
    have hPower (i : η) :
        ((∏ j, x j ^ exponent i j) * unit i) ^ weight i =
          (∏ j, x j ^ (exponent i j * weight i)) * unit i ^ weight i := by
      rw [Real.mul_rpow (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j) _) (hu i),
        ← Real.finsetProd_rpow _ _ (fun j _ ↦ Real.rpow_nonneg (hx j) _) _]
      exact congrArg (· * unit i ^ weight i)
        (Finset.prod_congr rfl fun j _ ↦ (Real.rpow_mul (hx j) _ _).symm)
    -- Interchange the two finite products before summing exponents at each axis.
    calc
      _ = ∏ i, (∏ j, x j ^ (exponent i j * weight i)) * unit i ^ weight i :=
        Finset.prod_congr rfl fun i _ ↦ (hRemove i).trans (hPower i)
      _ = (∏ j, ∏ i, x j ^ (exponent i j * weight i)) * ∏ i, unit i ^ weight i := by
        rw [Finset.prod_mul_distrib, Finset.prod_comm]
      _ = _ := congrArg (· * ∏ i, unit i ^ weight i) (Finset.prod_congr rfl fun j _ ↦
        (Real.rpow_sum_of_nonneg (hx j) fun i _ ↦ mul_nonneg (he i j) (hw i)).symm)

/-- For nonnegative coordinates and a nonnegative leading exponent vector, a monomial
with coordinatewise larger exponents factors into the leading monomial and the
monomial with residual exponents. -/
lemma prod_rpow_eq_mul_prod_rpow_sub {ι : Type*} [Fintype ι] {point leading exponent : ι → ℝ}
    (hPoint : 0 ≤ point) (hLeading : 0 ≤ leading) (hLe : leading ≤ exponent) :
    (∏ i, point i ^ exponent i) =
      (∏ i, point i ^ leading i) * ∏ i, point i ^ (exponent i - leading i) := by
  -- Nonnegative exponents allow the product identity on zero coordinates too.
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_add_of_nonneg (hPoint i) (hLeading i) (sub_nonneg.mpr (hLe i)), add_sub_cancel]

/-- Substitution by a common monomial factors the whole
regular expansion, even where that monomial vanishes. Exponents for the lower
terms are given in units of the corresponding missing ordinary degree. -/
lemma regularExpansion_factor_monomial {ι : Type*} [Fintype ι] {point least : ι → ℝ}
    (hPoint : 0 ≤ point) (hLeastNonneg : 0 ≤ least) {d : ℕ} (degrees : Finset ℕ)
    (hDegrees : ∀ i ∈ degrees, i ≤ d) (exponent : ℕ → ι → ℝ)
    (hLeast : ∀ i ∈ degrees, least ≤ exponent i) (lower : ℕ → ℝ)
    (leading : ℝ → ℝ) (v : ℝ) :
    let M := ∏ k, point k ^ least k
    let R (i : ℕ) := ∏ k, point k ^ (exponent i k - least k)
    (M * v) ^ d * leading (M * v) +
        ∑ i ∈ degrees, (M * v) ^ i * (∏ k, point k ^ exponent i k) ^ (d - i) * lower i =
      M ^ d * (v ^ d * leading (M * v) +
        ∑ i ∈ degrees, v ^ i * R i ^ (d - i) * lower i) := by
  intro M R
  -- Distribute the common factor; each lower term supplies its missing power.
  rw [mul_add, Finset.mul_sum, mul_pow, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hFactor : (∏ k, point k ^ exponent i k) = M * R i :=
    prod_rpow_eq_mul_prod_rpow_sub hPoint hLeastNonneg (hLeast i hi)
  rw [hFactor, mul_pow, mul_pow]
  -- Group the two powers of `M` without dividing by its value.
  have hPower : M ^ i * M ^ (d - i) = M ^ d := by
    rw [← pow_add, Nat.add_sub_of_le (hDegrees i hi)]
  calc
    M ^ i * v ^ i * (M ^ (d - i) * R i ^ (d - i)) * lower i =
        (M ^ i * M ^ (d - i)) * (v ^ i * R i ^ (d - i) * lower i) := by ring
    _ = _ := by rw [hPower]

/-- At the all-zero point, the product with exponents given by the coordinatewise
difference between an exponent and a lower bound is the indicator that they agree. -/
lemma prod_zero_rpow_sub_eq_ite {ι : Type*} [Fintype ι] {leading exponent : ι → ℝ}
    (hLe : leading ≤ exponent) :
    (∏ i, (0 : ℝ) ^ (exponent i - leading i)) = if exponent = leading then 1 else 0 := by
  classical
  by_cases hEq : exponent = leading
  · -- At the least exponent every residual exponent vanishes.
    simp only [hEq, sub_self, Real.rpow_zero, Finset.prod_const_one, ite_true]
  · -- Otherwise a strictly positive residual exponent forces one factor to vanish.
    obtain ⟨i, hi⟩ : ∃ i, exponent i ≠ leading i :=
      not_forall.mp (fun h ↦ hEq (funext h))
    have hPos := lt_of_le_of_ne (hLe i) (Ne.symm hi)
    rw [ite_eq_right hEq]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Real.zero_rpow (sub_pos.mpr hPos).ne')

/-- A natural power of a finite monomial on nonnegative coordinates multiplies
each real exponent by that degree. -/
lemma prod_rpow_pow {ι : Type*} [Fintype ι] {point : ι → ℝ} (hPoint : 0 ≤ point)
    (least : ι → ℝ) (degree : ℕ) :
    (∏ i, point i ^ least i) ^ degree = ∏ i, point i ^ (least i * (degree : ℝ)) := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.rpow_mul_natCast (hPoint i) (least i) degree).symm

end Real
