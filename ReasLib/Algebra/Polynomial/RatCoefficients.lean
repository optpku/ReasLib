/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring

/-!
# Arithmetic on rational polynomial coefficient lists

`Polynomial.Rat.Coefficients` represents a polynomial by rational coefficients
in ascending order. The file defines zero-padded addition, scaling, convolution,
natural powers, and composition, and proves that real Horner evaluation respects
these operations.

`Polynomial.Rat.affineCoefficients` computes the coefficients after substituting
`a + b * X` by summing binomial contributions from the original coefficients.
Evaluating the resulting list at `x` gives the original value at `a + b * x`.
-/

@[expose] public section

namespace Polynomial.Rat

open scoped BigOperators

/-- Ascending rational power coefficients. This representation has computable
arithmetic, unlike deciding equality of quotient-based `Polynomial` values. -/
abbrev Coefficients := List ℚ

/-- Real evaluation by Horner's rule. -/
noncomputable def evaluate : Coefficients → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * evaluate p x

/-- Addition with zero padding. -/
def add : Coefficients → Coefficients → Coefficients
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- Rational scalar multiplication. -/
def scale (a : ℚ) (p : Coefficients) : Coefficients := p.map (a * ·)

/-- Convolution, arranged as Horner recursion in the first input. -/
def multiply : Coefficients → Coefficients → Coefficients
  | [], _ => []
  | _, [] => []
  | a :: p, q => add (scale a q) (0 :: multiply p q)

/-- Natural powers in the coefficient representation. -/
def power (p : Coefficients) : ℕ → Coefficients
  | 0 => [1]
  | n + 1 => multiply p (power p n)

/-- Composition, again by Horner recursion. -/
def compose : Coefficients → Coefficients → Coefficients
  | [], _ => []
  | a :: p, q => add [a] (multiply q (compose p q))

/-- The empty coefficient list evaluates to zero. -/
@[simp] theorem evaluate_nil (x : ℝ) : evaluate [] x = 0 := rfl

/-- A leading coefficient in ascending order contributes the constant term in Horner evaluation. -/
@[simp] theorem evaluate_cons (a : ℚ) (p : Coefficients) (x : ℝ) :
    evaluate (a :: p) x = a + x * evaluate p x := rfl

/-- Real evaluation of zero-padded coefficient addition is the sum of the two evaluations. -/
theorem evaluate_add (p q : Coefficients) (x : ℝ) :
    evaluate (add p q) x = evaluate p x + evaluate q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp [add, ih]; ring

/-- Scaling a coefficient list by a rational scales its real value by the cast scalar. -/
theorem evaluate_scale (a : ℚ) (p : Coefficients) (x : ℝ) :
    evaluate (scale a p) x = a * evaluate p x := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    change ((a * b : ℚ) : ℝ) + x * evaluate (scale a p) x =
      (a : ℝ) * ((b : ℝ) + x * evaluate p x)
    rw [_root_.Rat.cast_mul, ih]
    ring

/-- Real evaluation takes convolution of coefficient lists to multiplication. -/
theorem evaluate_multiply (p q : Coefficients) (x : ℝ) :
    evaluate (multiply p q) x = evaluate p x * evaluate q x := by
  induction p generalizing q with
  | nil => simp [multiply]
  | cons a p ih =>
    cases q with
    | nil => simp [multiply]
    | cons b q => simp [multiply, evaluate_add, evaluate_scale, ih]; ring

/-- Real evaluation of the coefficient list for a natural power is the corresponding real power. -/
theorem evaluate_power (p : Coefficients) (n : ℕ) (x : ℝ) :
    evaluate (power p n) x = evaluate p x ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power, evaluate_multiply, ih, pow_succ, mul_comm]

/-- Real evaluation of a composition substitutes the inner list’s value into the outer list. -/
theorem evaluate_compose (p q : Coefficients) (x : ℝ) :
    evaluate (compose p q) x = evaluate p (evaluate q x) := by
  induction p with
  | nil => simp [compose]
  | cons a p ih => simp [compose, evaluate_add, evaluate_multiply, ih]

/-- Sum a list of coefficient vectors. -/
def sum : List Coefficients → Coefficients := List.foldr add []

/-- Real evaluation of a sum of coefficient lists is the sum of their real evaluations. -/
theorem evaluate_sum (ps : List Coefficients) (x : ℝ) :
    evaluate (sum ps) x = (ps.map (fun p ↦ evaluate p x)).sum := by
  induction ps with
  | nil => simp [sum]
  | cons p ps ih =>
    change evaluate (add p (sum ps)) x =
      evaluate p x + (ps.map (fun p ↦ evaluate p x)).sum
    rw [evaluate_add, ih]

/-- Horner evaluation of a concatenation shifts the second list's contribution
by the length of the first list. -/
theorem evaluate_append (p q : Coefficients) (x : ℝ) :
    evaluate (p ++ q) x = evaluate p x + x ^ p.length * evaluate q x := by
  induction p with
  | nil => simp [evaluate]
  | cons a p ih => simp [evaluate, ih, pow_succ]; ring

/-- A coefficient list consisting entirely of zeros evaluates to zero at every real point. -/
theorem evaluate_zeroes (n : ℕ) (x : ℝ) : evaluate (List.replicate n 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Horner evaluation of tabulated ascending rational coefficients equals the real
power sum indexed by the same finite vector. -/
theorem evaluate_ofFn (n : ℕ) (c : Fin (n + 1) → ℚ) (x : ℝ) :
    evaluate (List.ofFn c) x = ∑ k : Fin (n + 1), (c k : ℝ) * x ^ (k : ℕ) := by
  induction n with
  | zero => simp [List.ofFn_succ]
  | succ n ih =>
    rw [List.ofFn_succ, evaluate_cons, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.val_succ, pow_succ]
    ring

/-- Direct coefficient formula for an affine substitution. Unlike recursive
Horner composition, this finite triangular formula does not duplicate recursive
tail computations during kernel reduction. -/
def affineCoefficients (n : ℕ) (p : Fin (n + 1) → ℚ) (a b : ℚ) : Coefficients :=
  List.ofFn (fun j : Fin (n + 1) ↦ ∑ k : Fin (n + 1),
    if (j : ℕ) ≤ (k : ℕ) then
      p k * (Nat.fast_choose k j : ℚ) * a ^ ((k : ℕ) - j) * b ^ (j : ℕ)
    else 0)

/-- Real evaluation of the affine coefficient list at `x` equals evaluation of the
original coefficients at `a + b * x`. -/
theorem evaluate_affineCoefficients (n : ℕ) (p : Fin (n + 1) → ℚ) (a b : ℚ) (x : ℝ) :
    evaluate (affineCoefficients n p a b) x =
      evaluate (List.ofFn p) ((a : ℝ) + b * x) := by
  unfold affineCoefficients
  rw [evaluate_ofFn, evaluate_ofFn]
  simp only [_root_.Rat.cast_sum, apply_ite, _root_.Rat.cast_mul,
    _root_.Rat.cast_natCast, _root_.Rat.cast_pow, _root_.Rat.cast_zero, ← Nat.choose_eq_fast_choose]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hsub : (Finset.range (n + 1)).filter (fun j ↦ j ≤ (k : ℕ)) =
      Finset.range ((k : ℕ) + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have hk := k.isLt
    omega
  have hfin := Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (if j ≤ (k : ℕ) then
      (p k : ℝ) * (Nat.choose k j : ℝ) * (a : ℝ) ^ ((k : ℕ) - j) *
        (b : ℝ) ^ j else 0) * x ^ j) (n + 1)
  calc
    (∑ j : Fin (n + 1),
      (if (j : ℕ) ≤ (k : ℕ) then
        (p k : ℝ) * (Nat.choose k j : ℝ) * (a : ℝ) ^ ((k : ℕ) - j) *
          (b : ℝ) ^ (j : ℕ) else 0) * x ^ (j : ℕ)) =
      ∑ j ∈ Finset.range (n + 1), if j ≤ (k : ℕ) then
        (p k : ℝ) * (Nat.choose k j : ℝ) * (a : ℝ) ^ ((k : ℕ) - j) *
          (b : ℝ) ^ j * x ^ j else 0 := by
        simpa only [ite_mul, zero_mul] using hfin
    _ = ∑ j ∈ Finset.range ((k : ℕ) + 1),
        (p k : ℝ) * (Nat.choose k j : ℝ) * (a : ℝ) ^ ((k : ℕ) - j) *
          (b : ℝ) ^ j * x ^ j := by
        rw [← Finset.sum_filter, hsub]
    _ = (p k : ℝ) * ((b : ℝ) * x + a) ^ (k : ℕ) := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    _ = _ := by rw [add_comm ((b : ℝ) * x)]

end Polynomial.Rat
