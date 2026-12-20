/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeAlgebra
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Difference substitution on sparse polynomial codes

Replacing each integer variable by a difference of two natural variables turns an integer
root into a natural assignment at which the substituted code vanishes. Every integer
assignment can be expressed as such a componentwise difference.

For `n := p.arity`, the assignment has two blocks of length `n`. The first carries `u` and
the second carries `v`, so variable `i` is replaced by `X i - X (n + i)`.

The monomial substitution traverses the exponent vector by structural recursion, carrying
the current index `i`. Evaluation requires `i + es.length ≤ n`, and the arity is at most
`n + i + es.length`. Starting at zero with an exponent vector of length at most `p.arity`
gives the whole-code bound `2 * p.arity`. The same recursion supplies the equations for
studying primitive recursiveness of the code transformation.

## Main definitions

* `Hilbert10.PolynomialCode.diffList`
* `Hilbert10.PolynomialCode.subUV`

## Main results

* `Hilbert10.PolynomialCode.eval_subUV`
* `Hilbert10.PolynomialCode.arity_subUV_le`
-/

namespace Hilbert10

namespace PolynomialCode

/-- The componentwise integer difference of two natural lists, truncated to the shorter list. -/
def diffList (u v : List ℕ) : List ℤ :=
  List.zipWith (fun a b => (a : ℤ) - (b : ℤ)) u v

/-- The difference assignment has the length of the shorter input list. -/
@[simp] theorem length_diffList (u v : List ℕ) :
    (diffList u v).length = min u.length v.length := by
  simp [diffList]

/-- For two nonempty lists, the difference assignment starts with the integer difference of
their heads and continues with the difference assignment of their tails. -/
@[simp] theorem diffList_cons (a b : ℕ) (u v : List ℕ) :
    diffList (a :: u) (b :: v) = ((a : ℤ) - (b : ℤ)) :: diffList u v := rfl

/-- At an index in bounds for both lists, dropping the preceding entries of the difference
assignment exposes the difference of the indexed entries, followed by the remaining suffix. -/
theorem drop_diffList : ∀ (i : ℕ) (u v : List ℕ), i < u.length → i < v.length →
    (diffList u v).drop i
      = ((u.getD i 0 : ℤ) - (v.getD i 0 : ℤ)) :: (diffList u v).drop (i + 1)
  | 0, a :: u, b :: v, _, _ => by simp [List.getD]
  | i + 1, a :: u, b :: v, hu, hv => by
    have ih := drop_diffList i u v (by simpa using hu) (by simpa using hv)
    simpa [List.getD] using ih

/-- The natural parts of an integer list and of its entrywise negation recover the original
list by componentwise subtraction. -/
theorem diffList_toNat (y : List ℤ) :
    diffList (y.map Int.toNat) (y.map fun z => (-z).toNat) = y := by
  induction y with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, diffList_cons, ih]
    congr 1
    omega

/-- The code for `uᵢ - vᵢ`, with `uᵢ` at index `i` and `vᵢ` at index `n + i`. -/
def diffVar (n i : ℕ) : PolynomialCode := add (X i) (neg (X (n + i)))

/-- The substitution applied to one exponent vector, carrying the index of the variable being
substituted for. -/
def subUVMonomialFrom (n : ℕ) : ℕ → MonomialCode → PolynomialCode
  | _, [] => one
  | i, e :: es => mul (npow (diffVar n i) e) (subUVMonomialFrom n (i + 1) es)

/-- **The difference substitution.** Each term's coefficient is kept and its monomial is
substituted; the results are appended, which is what `add` does on this representation. -/
def subUV (p : PolynomialCode) : PolynomialCode :=
  ⟨p.terms.flatMap fun t => (mul (const t.1) (subUVMonomialFrom p.arity 0 t.2)).terms⟩


/-! ### Arity -/

/-- The code for the difference at index `i` has arity `n + i + 1` when the second block
starts at index `n`. -/
@[simp] theorem arity_diffVar (n i : ℕ) : (diffVar n i).arity = n + i + 1 := by
  simp only [diffVar, arity_add, arity_neg, arity_X]
  omega

/-- Substituting an exponent vector `es` from index `i` with second-block offset `n`
produces a code of arity at most `n + i + es.length`. -/
theorem arity_subUVMonomialFrom (n : ℕ) : ∀ (i : ℕ) (es : MonomialCode),
    (subUVMonomialFrom n i es).arity ≤ n + i + es.length
  | _, [] => by simp [subUVMonomialFrom]
  | i, e :: es => by
    refine le_trans (arity_mul_le _ _) ?_
    have h1 : (npow (diffVar n i) e).arity ≤ n + i + 1 := by
      refine le_trans (arity_npow_le _ e) ?_
      simp
    have h2 := arity_subUVMonomialFrom n (i + 1) es
    simp only [List.length_cons, max_le_iff]
    omega

/-- The difference substitution at most doubles the arity of `p`. Every exponent vector
has length at most `p.arity`, and substitution starts at index zero. -/
theorem arity_subUV_le (p : PolynomialCode) : (subUV p).arity ≤ 2 * p.arity := by
  refine arity_le_of_forall_term_length_le fun t ht => ?_
  simp only [subUV, List.mem_flatMap] at ht
  obtain ⟨s, hs, hts⟩ := ht
  have hlen : s.2.length ≤ p.arity := length_le_arity hs
  have hb : (mul (const s.1) (subUVMonomialFrom p.arity 0 s.2)).arity ≤ 2 * p.arity := by
    refine le_trans (arity_mul_le _ _) ?_
    have := arity_subUVMonomialFrom p.arity 0 s.2
    simp only [arity_const, max_le_iff]
    omega
  exact le_trans (length_le_arity hts) hb

/-! ### Evaluation -/

/-- If `u` has length `n` and `i < n`, evaluating the substituted variable at `u ++ v`
gives the integer difference of the entries at index `i`, using zero for a missing entry. -/
theorem eval_diffVar {n i : ℕ} {u v : List ℕ} (hu : u.length = n) (hi : i < n) :
    eval (diffVar n i) (u ++ v) = (u.getD i 0 : ℤ) - (v.getD i 0 : ℤ) := by
  have h1 : (u ++ v).getD i 0 = u.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hu ▸ hi)]
  have h2 : (u ++ v).getD (n + i) 0 = v.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : u.length ≤ n + i), hu]
  simp only [diffVar, eval_add, eval_neg, eval_X, h1, h2]
  ring

/-- When both input blocks have length `n` and the exponent vector fits from index `i`,
evaluation after substitution agrees with integer monomial evaluation on the difference
assignment with its first `i` entries dropped. -/
theorem eval_subUVMonomialFrom {n : ℕ} {u v : List ℕ} (hu : u.length = n) (hv : v.length = n) :
    ∀ (i : ℕ) (es : MonomialCode), i + es.length ≤ n →
      eval (subUVMonomialFrom n i es) (u ++ v)
        = evalMonomialInt es ((diffList u v).drop i)
  | _, [], _ => by
    rw [show subUVMonomialFrom n _ [] = one from rfl, eval_one]
    rfl
  | i, e :: es, hle => by
    have hi : i < n := by simp only [List.length_cons] at hle; omega
    have hrec := eval_subUVMonomialFrom (u := u) (v := v) hu hv (i + 1) es
      (by simp only [List.length_cons] at hle; omega)
    have hdrop := drop_diffList i u v (by omega) (by omega)
    rw [show subUVMonomialFrom n i (e :: es)
        = mul (npow (diffVar n i) e) (subUVMonomialFrom n (i + 1) es) from rfl,
      eval_mul, eval_npow, eval_diffVar hu hi, hrec, hdrop, evalMonomialInt]

/-- For natural assignment lists `u` and `v` each of length `p.arity`, evaluating the
substituted code on `u ++ v` gives the integer evaluation of `p` on their componentwise
difference. -/
theorem eval_subUV (p : PolynomialCode) {u v : List ℕ}
    (hu : u.length = p.arity) (hv : v.length = p.arity) :
    eval (subUV p) (u ++ v) = evalInt p (diffList u v) := by
  simp only [subUV, eval, evalInt, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have hlen : t.2.length ≤ p.arity := length_le_arity ht
  have h := eval_subUVMonomialFrom (u := u) (v := v) hu hv 0 t.2 (by omega)
  simp only [List.drop_zero] at h
  have := eval_mul (const t.1) (subUVMonomialFrom p.arity 0 t.2) (u ++ v)
  simp only [eval_const] at this
  rw [show ((mul (const t.1) (subUVMonomialFrom p.arity 0 t.2)).terms.map
      fun s => s.1 * evalMonomial s.2 (u ++ v)).sum
      = eval (mul (const t.1) (subUVMonomialFrom p.arity 0 t.2)) (u ++ v) from rfl, this, h]


end PolynomialCode

open PolynomialCode

/-- A polynomial code has an integer root if and only if its difference substitution
has a natural root. -/
theorem intSolvable_iff_natSolvable_subUV (p : PolynomialCode) :
    IntSolvable p ↔ NatSolvable (subUV p) := by
  constructor
  · rintro ⟨x, hx⟩
    -- normalise the integer witness, then split it componentwise
    obtain ⟨y, hylen, hy⟩ := exists_length_eq_arity_evalInt_eq p x
    refine ⟨y.map Int.toNat ++ y.map fun z => (-z).toNat, ?_⟩
    rw [eval_subUV p (by simpa using hylen) (by simpa using hylen), diffList_toNat, hy, hx]
  · rintro ⟨w, hw⟩
    -- normalise the natural witness to exactly `2 * p.arity`, then split it in half
    set n := p.arity with hn
    obtain ⟨w', hw'len, hw'eval⟩ := exists_length_eq_eval_eq (subUV p) w (arity_subUV_le p)
    refine ⟨diffList (w'.take n) (w'.drop n), ?_⟩
    have hu : (w'.take n).length = n := by
      simp only [List.length_take, hw'len]
      omega
    have hv : (w'.drop n).length = n := by
      simp only [List.length_drop, hw'len]
      omega
    rw [← eval_subUV p hu hv, List.take_append_drop, hw'eval, hw]

end Hilbert10
