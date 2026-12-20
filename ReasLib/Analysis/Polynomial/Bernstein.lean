/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Bernstein expansions and uniform approximation

This module gives monomial coefficient formulas for the Bernstein basis. On `[0, 1]`,
a common lower bound for the coefficients in a Bernstein expansion also bounds the
polynomial from below. A positive bound thus certifies positivity on the unit interval
or, by an affine change of variable, on any nondegenerate closed interval. The Bernstein
approximations of a continuous function on `[0, 1]` converge in the supremum norm.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

namespace Polynomial

open scoped BigOperators Polynomial

/-- The degree-`j` coefficient of `(1 - X)^n` is the signed binomial coefficient. -/
theorem coeff_one_sub_X_pow (R : Type*) [CommRing R] (n j : ℕ) :
    ((1 - X : R[X]) ^ n).coeff j = (n.choose j : R) * (-1) ^ j := by
  have hb : (1 - X : R[X]) ^ n = ∑ i ∈ Finset.range (n + 1),
      C ((n.choose i : R) * (-1) ^ i) * X ^ i := by
    rw [sub_eq_add_neg, add_comm (1 : R[X]), add_pow]
    apply Finset.sum_congr rfl
    intro i _
    simp only [one_pow, mul_one, map_mul, map_natCast, map_pow]
    rw [show (-X : R[X]) = C (-1) * X by simp, mul_pow]
    ring
  rw [hb, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp [Ne.symm hbj]
  · intro hj
    have hnj : n < j := by simpa using hj
    simp [Nat.choose_eq_zero_of_lt hnj]

/-- The degree-`j` coefficient of the degree-`n` Bernstein basis polynomial indexed by
`k` vanishes below `k`. Above and including `k` it is the shifted signed binomial coefficient
scaled by `n.choose k`. -/
theorem coeff_bernsteinPolynomial (R : Type*) [CommRing R] (n k j : ℕ) :
    (bernsteinPolynomial R n k).coeff j =
      if k ≤ j then (n.choose k : R) * (Nat.choose (n - k) (j - k) : R) *
        (-1) ^ (j - k) else 0 := by
  rw [bernsteinPolynomial, mul_assoc, ← C_eq_natCast, coeff_C_mul,
    coeff_X_pow_mul', coeff_one_sub_X_pow]
  split_ifs <;> simp_all [mul_assoc]

/-- The real polynomial with coefficient vector `c` in the degree-`n` Bernstein basis
on `[0,1]`. -/
@[expose] noncomputable def bernsteinExpansion (n : ℕ) (c : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ k, Polynomial.C (c k) * bernsteinPolynomial ℝ n k

/-- On the closed unit interval, a Bernstein expansion evaluates to the sum of its
coefficients weighted by the Bernstein basis functions at `x`. -/
theorem eval_bernsteinExpansion (n : ℕ) (c : Fin (n + 1) → ℝ) (x : unitInterval) :
    (bernsteinExpansion n c).eval (x : ℝ) = ∑ k : Fin (n + 1), c k * bernstein n k x := by
  change (bernsteinExpansion n c).eval (x : ℝ) =
    ∑ k : Fin (n + 1), c k * (bernsteinPolynomial ℝ n k).eval (x : ℝ)
  simp only [bernsteinExpansion, eval_finsetSum, eval_mul, eval_C]

/-- A common real lower bound on the Bernstein coefficients bounds the polynomial
from below at every point of the closed unit interval. -/
theorem le_eval_bernsteinExpansion (n : ℕ) (c : Fin (n + 1) → ℝ) (δ : ℝ)
    (hc : ∀ k, δ ≤ c k) (x : unitInterval) :
    δ ≤ (bernsteinExpansion n c).eval (x : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦
    mul_le_mul_of_nonneg_right (hc k) (bernstein_nonneg (n := n) (ν := k) (x := x)))
  have hsum := bernstein.probability n x
  have hleft : (∑ k : Fin (n + 1), δ * bernstein n k x) = δ := by
    rw [← Finset.mul_sum, hsum, mul_one]
  rw [hleft] at h
  rw [eval_bernsteinExpansion]
  exact h

/-- A polynomial equal to a Bernstein expansion with all coefficients bounded below
by a positive real margin is strictly positive on the closed unit interval. -/
theorem eval_pos_of_bernsteinExpansion {p : ℝ[X]} (n : ℕ)
    (c : Fin (n + 1) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ k, δ ≤ c k) (hp : p = bernsteinExpansion n c)
    (x : unitInterval) : 0 < p.eval (x : ℝ) := by
  rw [hp]
  exact hδ.trans_le (le_eval_bernsteinExpansion n c δ hc x)

/-- A polynomial is strictly positive on `[a, b]` when `a < b` and its evaluation
under the affine map `t ↦ a + (b - a) * t` agrees on `[0,1]` with a Bernstein
expansion whose coefficients have a positive real lower bound. -/
theorem eval_pos_on_Icc_of_bernsteinExpansion {p : ℝ[X]} (a b : ℝ) (hab : a < b)
    (n : ℕ) (c : Fin (n + 1) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ k, δ ≤ c k)
    (hp : ∀ t : unitInterval,
      p.eval (a + (b - a) * (t : ℝ)) = (bernsteinExpansion n c).eval (t : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 < p.eval x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let t : unitInterval := ⟨(x - a) / (b - a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) hba.le
    · exact (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
  have hxt : a + (b - a) * (t : ℝ) = x := by
    dsimp [t]
    rw [mul_div_cancel₀ _ (ne_of_gt hba)]
    ring
  rw [← hxt, hp t]
  exact hδ.trans_le (le_eval_bernsteinExpansion n c δ hc t)

end Polynomial

open Filter ContinuousMap
open scoped unitInterval

/-- The Bernstein approximations of a real-valued continuous map `f` on the closed unit
interval converge to `f` in the supremum norm, equivalently uniformly on the interval. -/
theorem bernsteinApproximation.tendsto_norm_sub_zero (f : C(unitInterval, ℝ)) :
    Tendsto (fun n : ℕ ↦ ‖bernsteinApproximation n f - f‖) atTop (nhds 0) := by
  simpa only [dist_eq_norm] using
    tendsto_iff_dist_tendsto_zero.mp (bernsteinApproximation_uniform f)
