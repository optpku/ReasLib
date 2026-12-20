/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Data.Nat.Digits.Defs

/-!
# Kronecker substitution for natural coefficient lists

Ascending coefficient lists support zero-extended addition, convolution and powers.
Evaluation packs the coefficients into a natural number, and fixed-length digit extraction
recovers them when the base exceeds each coefficient.
-/

@[expose] public section

namespace Polynomial.Nat

/-- Extract exactly `m` digits of `x` at base `b`, starting with the least significant digit.
The recursion pads with zeros when the quotient reaches zero and discards the quotient after
the requested number of steps. -/
def unpack (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, x => (x % b) :: unpack b m (x / b)

/-- Extraction of zero digits gives the empty list. -/
@[simp] lemma unpack_zero (b x : ℕ) : unpack b 0 x = [] := rfl

/-- The first digit is the remainder modulo `b`, and the remaining digits come from the
quotient. -/
@[simp] lemma unpack_succ (b m x : ℕ) :
    unpack b (m + 1) x = (x % b) :: unpack b m (x / b) := rfl

/-- If every coefficient is smaller than the positive base `b`, evaluation at `b` followed
by extraction at the original length recovers the coefficient list exactly. -/
theorem unpack_ofDigits (b : ℕ) (hb : 0 < b) :
    ∀ p : List ℕ, (∀ a ∈ p, a < b) → unpack b p.length (Nat.ofDigits b p) = p := by
  intro p
  induction p with
  | nil => intro _; rfl
  | cons a p ih =>
    intro hlt
    have ha : a < b := hlt a (List.mem_cons_self ..)
    have hp : ∀ x ∈ p, x < b := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hmod : (a + b * Nat.ofDigits b p) % b = a := by
      rw [_root_.Nat.add_mul_mod_self_left, _root_.Nat.mod_eq_of_lt ha]
    have hdiv : (a + b * Nat.ofDigits b p) / b = Nat.ofDigits b p := by
      rw [_root_.Nat.add_mul_div_left _ _ hb, _root_.Nat.div_eq_of_lt ha, Nat.zero_add]
    simp only [List.length_cons, Nat.ofDigits_cons, unpack_succ, hmod, hdiv, ih hp]

/-- Add two ascending natural coefficient lists termwise, keeping the unmatched tail of the
longer list. -/
def add : List ℕ → List ℕ → List ℕ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, c :: q => (a + c) :: add p q

/-- Convolve ascending natural coefficient lists by adding the right list scaled by the left
head to the shifted recursive product. With an empty right list, the output has one zero for
each coefficient of the left list. -/
def mul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => add (q.map (fun c => a * c)) (0 :: mul p q)

/-- Compute the coefficient list of the `k`-th power by repeated convolution, starting
from `[1]` at exponent zero. -/
def pow (p : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => mul p (pow p k)

/-- Evaluation at any natural base preserves zero-extended coefficient addition. -/
lemma ofDigits_add (p q : List ℕ) (b : ℕ) :
    Nat.ofDigits b (add p q) = Nat.ofDigits b p + Nat.ofDigits b q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons c q =>
      simp only [add, Nat.ofDigits_cons, ih]
      ring

/-- Evaluation at any natural base sends coefficient convolution to multiplication. -/
lemma ofDigits_mul (p q : List ℕ) (b : ℕ) :
    Nat.ofDigits b (mul p q) = Nat.ofDigits b p * Nat.ofDigits b q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul, ofDigits_add, ← Nat.mul_ofDigits, Nat.ofDigits_cons, ih]
    ring

/-- Evaluation of the coefficient list of a power is the corresponding power of the
evaluation. -/
lemma ofDigits_pow (p : List ℕ) (b k : ℕ) :
    Nat.ofDigits b (pow p k) = Nat.ofDigits b p ^ k := by
  induction k with
  | zero => simp [pow]
  | succ k ih =>
    simp only [pow, ofDigits_mul, ih, pow_succ]
    ring

/-- Every coefficient is at most the sum of the coefficients, which is the value at `1`. -/
lemma mem_le_ofDigits_one : ∀ (q : List ℕ) (a : ℕ), a ∈ q → a ≤ Nat.ofDigits 1 q := by
  intro q
  induction q with
  | nil => intro a ha; cases ha
  | cons c q ih =>
    intro a ha
    rcases List.mem_cons.1 ha with h | h
    · subst h
      simp
    · have := ih a h
      simp only [Nat.ofDigits_cons, one_mul]
      omega

/-- Kronecker substitution recovers the coefficient list of the `k`-th power from the
single natural number `Nat.ofDigits b p ^ k`. The positive base `b` must exceed
`Nat.ofDigits 1 p ^ k`, the sum of the power's coefficients. -/
theorem unpack_pow (b : ℕ) (hb : 0 < b) (p : List ℕ) (k : ℕ)
    (hbound : Nat.ofDigits 1 p ^ k < b) :
    unpack b (pow p k).length (Nat.ofDigits b p ^ k) = pow p k := by
  rw [← ofDigits_pow p b k]
  refine unpack_ofDigits b hb _ fun a ha => ?_
  have h1 : a ≤ Nat.ofDigits 1 (pow p k) := mem_le_ofDigits_one _ a ha
  rw [ofDigits_pow] at h1
  omega

end Polynomial.Nat
