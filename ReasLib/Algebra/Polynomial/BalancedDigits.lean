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

public import ReasLib.Algebra.Polynomial.IntCoefficients
import Mathlib.Tactic.Linarith

/-!
# Balanced digit extraction

Fixed-length extraction recovers ascending integer coefficients from their Horner encoding
when each coefficient has absolute value strictly less than half the positive base.
-/

@[expose] public section

namespace Polynomial.Int

/-- Choose a balanced representative of `x` modulo `b`. For positive `b`, this lies in
`[-b/2, b/2)` with rational endpoints, so a half-base tie takes the negative representative. -/
def balancedDigit (b x : ℤ) : ℤ := if 2 * (x % b) < b then x % b else x % b - b

/-- Extract exactly `m` balanced digits of `x` in ascending order, subtracting each chosen
digit before dividing by `b`. -/
def unpackBalanced (b : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | m + 1, x => balancedDigit b x :: unpackBalanced b m ((x - balancedDigit b x) / b)

/-- Extraction of zero balanced digits gives the empty list. -/
@[simp] lemma unpackBalanced_zero (b x : ℤ) : unpackBalanced b 0 x = [] := rfl

/-- Extraction takes the balanced representative first and recurses on the quotient after
subtracting that representative. -/
@[simp] lemma unpackBalanced_succ (b : ℤ) (m : ℕ) (x : ℤ) :
    unpackBalanced b (m + 1) x =
      balancedDigit b x :: unpackBalanced b m ((x - balancedDigit b x) / b) := rfl

/-- At positive base `b`, the balanced digit of `c + b * N` is `c` if `2 * |c| < b`. -/
lemma balancedDigit_add_mul (b c N : ℤ) (hb : 0 < b) (hc : 2 * |c| < b) :
    balancedDigit b (c + b * N) = c := by
  have hmod : (c + b * N) % b = c % b := _root_.Int.add_mul_emod_self_left c b N
  by_cases h : 0 ≤ c
  · rw [abs_of_nonneg h] at hc
    have hcb : c < b := by linarith
    have hx : (c + b * N) % b = c := by rw [hmod, _root_.Int.emod_eq_of_lt h hcb]
    simp only [balancedDigit, hx]
    split_ifs
    omega
  · have h' : c < 0 := not_le.1 h
    rw [abs_of_neg h'] at hc
    have hcb : c % b = c + b := by
      have e1 : (c + b) % b = c % b := by simp
      have e2 : (c + b) % b = c + b := _root_.Int.emod_eq_of_lt (by linarith) (by linarith)
      omega
    have hx : (c + b * N) % b = c + b := by rw [hmod, hcb]
    simp only [balancedDigit, hx]
    split_ifs <;> omega

/-- Balanced digit extraction at a positive base `b` recovers the ascending integer
coefficient list from its encoding when every coefficient `a` satisfies `2 * |a| < b`. -/
theorem unpackBalanced_encoded (b : ℤ) (hb : 0 < b) :
    ∀ p : List ℤ, (∀ a ∈ p, 2 * |a| < b) → unpackBalanced b p.length (encoded b p) = p := by
  intro p
  induction p with
  | nil => intro _; rfl
  | cons a p ih =>
    intro hlt
    have ha : 2 * |a| < b := hlt a (List.mem_cons_self ..)
    have hp : ∀ x ∈ p, 2 * |x| < b := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have hd : balancedDigit b (a + b * encoded b p) = a := balancedDigit_add_mul b a _ hb ha
    have hq : (a + b * encoded b p - a) / b = encoded b p := by
      rw [add_sub_cancel_left, _root_.Int.mul_ediv_cancel_left _ hb.ne']
    simp only [List.length_cons, encoded_cons, unpackBalanced_succ, hd, hq, ih hp]

/-- The round trip, tolerating extra room: unpacking to length `m ≥ p.length` returns `p`
zero-padded. -/
theorem unpackBalanced_encoded_le (β : ℤ) (hβ : 0 < β) :
    ∀ (m : ℕ) (p : List ℤ), p.length ≤ m → (∀ a ∈ p, 2 * |a| < β) →
      unpackBalanced β m (encoded β p) = p ++ List.replicate (m - p.length) 0 := by
  intro m
  induction m with
  | zero =>
    intro p hlen _
    simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)]
  | succ m ih =>
    intro p hlen hb
    cases p with
    | nil =>
      have h0 : balancedDigit β 0 = 0 := by
        have : (0 : ℤ) % β = 0 := _root_.Int.zero_emod β
        simp only [balancedDigit, this]
        split_ifs <;> omega
      simp only [encoded_nil, unpackBalanced_succ, h0, List.nil_append, List.length_nil,
        Nat.sub_zero, List.replicate_succ]
      have := ih [] (Nat.zero_le m) (by simp)
      simpa using this
    | cons a p =>
      have ha : 2 * |a| < β := hb a (List.mem_cons_self ..)
      have hp : ∀ x ∈ p, 2 * |x| < β := fun x hx => hb x (List.mem_cons_of_mem _ hx)
      have hd : balancedDigit β (a + β * encoded β p) = a := balancedDigit_add_mul β a _ hβ ha
      have hq : (a + β * encoded β p - a) / β = encoded β p := by
        rw [add_sub_cancel_left, _root_.Int.mul_ediv_cancel_left _ hβ.ne']
      simp only [encoded_cons, unpackBalanced_succ, hd, hq, List.length_cons]
      rw [ih p (by simpa using Nat.le_of_succ_le_succ hlen) hp]
      simp

/-- Packing is injective on lists of the same length with coefficients below `β/2`. -/
lemma eq_of_encoded_eq_of_balanced (β : ℤ) (hβ : 0 < β) (p q : List ℤ)
    (hp : ∀ a ∈ p, 2 * |a| < β) (hq : ∀ a ∈ q, 2 * |a| < β)
    (hlen : p.length = q.length) (h : encoded β p = encoded β q) : p = q := by
  have h1 := unpackBalanced_encoded β hβ p hp
  have h2 := unpackBalanced_encoded β hβ q hq
  rw [← h1, ← h2, hlen, h]

/-- Lists of strictly balanced digits with equal encodings at a positive base
have equal Horner evaluations in any ring when both lengths fit in `m`. -/
theorem horner_eq_of_encoded_eq_of_length_le {R : Type*} [Ring R]
    (β : ℤ) (hβ : 0 < β) (m : ℕ) (p q : List ℤ)
    (hlenP : p.length ≤ m) (hlenQ : q.length ≤ m)
    (hp : ∀ a ∈ p, 2 * |a| < β) (hq : ∀ a ∈ q, 2 * |a| < β)
    (h : encoded β p = encoded β q) (x : R) : horner x p = horner x q := by
  have hP := unpackBalanced_encoded_le β hβ m p hlenP hp
  have hQ := unpackBalanced_encoded_le β hβ m q hlenQ hq
  rw [h, hQ] at hP
  simpa only [horner_append_zeros] using congrArg (horner x) hP.symm

end Polynomial.Int
