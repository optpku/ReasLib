/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Hilbert10.PolynomialCode
public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeDenote
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Sparse codes for finite-arity polynomials

Every integer polynomial in `n` input variables and `m` witness variables has a
sparse code of arity at most `n + m`. The code denotes the polynomial with the
inputs indexed from zero and the witnesses indexed consecutively after them.

The construction uses exponent vectors of length `n + m`, so multiplication
by a variable increments the corresponding entry in each term. The denotation
identity gives equality of evaluations when the input and witness assignments
are concatenated in that order.
-/

@[expose] public section

namespace Hilbert10
namespace PolynomialCode
open MvPolynomial
variable {n m : ℕ}

/-- Incrementing a bounded exponent coordinate multiplies each denoted term by that variable. -/
theorem denote_mulX_aux (k : ℕ) :
    ∀ ts : List (ℤ × MonomialCode), (∀ t ∈ ts, k < t.2.length) →
      (ts.map fun t : ℤ × MonomialCode =>
          C t.1 * denoteMonomial (t.2.set k (t.2.getD k 0 + 1))).sum =
        (ts.map fun t : ℤ × MonomialCode => C t.1 * denoteMonomial t.2).sum * X k := by
  intro ts
  induction ts with
  | nil => intro _; simp
  | cons t ts ih =>
    intro hts
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun s hs => hts s (List.mem_cons_of_mem _ hs),
      denoteMonomial_set t.2 k (hts t (List.mem_cons_self ..))]
    ring

/-- The denotation of `mulX` is the original denotation multiplied by the variable. -/
theorem denote_mulX {k : ℕ} {q : PolynomialCode}
    (hq : ∀ t ∈ q.terms, k < t.2.length) : (mulX k q).denote = q.denote * X k := by
  simp only [mulX, denote, List.map_map]
  exact denote_mulX_aux k q.terms hq

/-! ### The coding theorem -/

/-- Every polynomial in `n` input and `m` witness variables has a code, whose denotation is
literally the renaming of that polynomial along the variable contract.

The auxiliary conclusion — that every exponent vector has length exactly `n + m` — is what
makes the induction go through; `arity ≤ n + m` follows. -/
theorem exists_code_aux (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ q : PolynomialCode, (∀ t ∈ q.terms, t.2.length = n + m) ∧
      q.denote = rename (varIndex n m) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨⟨[(r, List.replicate (n + m) 0)]⟩, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      simp [ht]
    · rw [denote_singleton, denoteMonomial_replicate_zero, mul_one, rename_C]
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, hlen₁, hden₁⟩ := h₁
    obtain ⟨q₂, hlen₂, hden₂⟩ := h₂
    refine ⟨⟨q₁.terms ++ q₂.terms⟩, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hlen₁ t h
      · exact hlen₂ t h
    · rw [denote_append, map_add, hden₁, hden₂]
  | mul_X p v h =>
    obtain ⟨q, hlen, hden⟩ := h
    refine ⟨mulX (varIndex n m v) q, length_mem_mulX hlen, ?_⟩
    rw [denote_mulX fun t ht => by rw [hlen t ht]; exact varIndex_lt v, hden, map_mul, rename_X]

/-- **Every finite-arity polynomial has a code.** The contract is denotation equality, not
evaluation agreement. -/
theorem exists_code (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    ∃ q : PolynomialCode, q.arity ≤ n + m ∧ q.denote = rename (varIndex n m) p := by
  obtain ⟨q, hlen, hden⟩ := exists_code_aux p
  refine ⟨q, ?_, hden⟩
  simp only [arity]
  have aux : ∀ ts : List (ℤ × MonomialCode), (∀ t ∈ ts, t.2.length = n + m) →
      (ts.map fun t : ℤ × MonomialCode => t.2.length).foldr max 0 ≤ n + m := by
    intro ts
    induction ts with
    | nil => intro _; simp
    | cons t ts ih =>
      intro hts
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (le_of_eq (hts t (List.mem_cons_self ..)))
        (ih fun s hs => hts s (List.mem_cons_of_mem _ hs))
  exact aux q.terms hlen

/-! ### Evaluation

Derived from the denotation contract, rather than proved separately by pointwise reasoning.
-/

/-- The ordered concatenation of finite-function lists retrieves the corresponding variable. -/
theorem getD_ofFn_append (x : Fin n → ℕ) (y : Fin m → ℕ) (v : Fin n ⊕ Fin m) :
    (List.ofFn x ++ List.ofFn y).getD (varIndex n m v) 0 = Sum.elim x y v := by
  cases v with
  | inl i =>
    have hi : varIndex n m (Sum.inl i) = (i : ℕ) := rfl
    rw [hi, List.getD_append _ _ _ _ (by simp)]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  | inr j =>
    have hj : varIndex n m (Sum.inr j) = n + (j : ℕ) := rfl
    rw [hj, List.getD_append_right _ _ _ _ (by simp)]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp

/-- Evaluating a code at inputs followed by witnesses agrees with evaluating the polynomial
it codes. Derived from the denotation contract via `eval_denote` and `eval_rename`, not by
pointwise reasoning about the code. -/
theorem eval_exists_code {p : MvPolynomial (Fin n ⊕ Fin m) ℤ} {q : PolynomialCode}
    (hq : q.denote = rename (varIndex n m) p) (x : Fin n → ℕ) (y : Fin m → ℕ) :
    q.eval (List.ofFn x ++ List.ofFn y) =
      MvPolynomial.eval (Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ)) p := by
  have hassign :
      (fun i => (((List.ofFn x ++ List.ofFn y).getD i 0 : ℕ) : ℤ)) ∘ varIndex n m =
        Sum.elim (fun i => (x i : ℤ)) fun j => (y j : ℤ) := by
    funext v
    simp only [Function.comp_apply, getD_ofFn_append x y v]
    cases v <;> rfl
  rw [← eval_denote q (List.ofFn x ++ List.ofFn y), hq, eval_rename, hassign]


end PolynomialCode
end Hilbert10
