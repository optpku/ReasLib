/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Computability.Primrec.List
import Lean.Elab.Command
import Lean.Meta.Structure

/-!
# Finite polynomial codes for Hilbert's tenth problem

A permissive list encoding of integer multivariate polynomials, with structural evaluation
and a presentation arity bound.
-/

@[expose] public section

namespace Hilbert10

/-- The exponent vector of a monomial: the `i`-th entry is the exponent of variable `i`. -/
abbrev MonomialCode := List ℕ

/-- A permissive sparse encoding of a multivariate integer polynomial as a list of
`(coefficient, exponent vector)` pairs. -/
inductive PolynomialCode where
  | mk (terms : List (ℤ × MonomialCode))

run_cmd Lean.Elab.Command.liftTermElabM <| Lean.withExporting do
  Lean.Meta.mkProjections ``PolynomialCode
    #[{ ref := ← Lean.getRef, projName := `Hilbert10.PolynomialCode.terms }] false
  Lean.addDocStringCore `Hilbert10.PolynomialCode.terms
    "The ordered list of terms of the polynomial, as `(coefficient, exponent vector)` pairs."

namespace PolynomialCode

/-- A polynomial code is equivalent to its ordered list of signed coefficients and
exponent vectors. -/
def equivTerms : PolynomialCode ≃ List (ℤ × MonomialCode) where
  toFun := terms
  invFun := mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- The primitive-recursive coding of polynomial codes transports the coding of their term lists
along `equivTerms`. -/
instance instPrimcodable : Primcodable PolynomialCode := Primcodable.ofEquiv _ equivTerms

/-- The ordered term-list projection is primitive recursive under the transported coding. -/
theorem primrec_terms : Primrec terms :=
  Primrec.of_equiv (e := equivTerms)

/-- Constructing a polynomial code from its ordered term list is primitive recursive. -/
theorem primrec_mk : Primrec mk :=
  Primrec.of_equiv_symm (e := equivTerms)

/-- The value of a monomial at an assignment, by structural recursion on the exponent
vector and the assignment in parallel. Variables past the end of the assignment are taken
to be `0`; note `(0 : ℤ) ^ 0 = 1`, so a zero exponent is harmless there. -/
def evalMonomial : MonomialCode → List ℕ → ℤ
  | [], _ => 1
  | e :: es, [] => (0 : ℤ) ^ e * evalMonomial es []
  | e :: es, v :: vs => (v : ℤ) ^ e * evalMonomial es vs

/-- The value of an encoded polynomial at an assignment. -/
def eval (p : PolynomialCode) (x : List ℕ) : ℤ :=
  (p.terms.map fun t => t.1 * evalMonomial t.2 x).sum

/-- A presentation upper bound on the number of variables: the maximum exponent-vector
length. Trailing zero exponents inflate it, which is harmless — see the module docstring. -/
def arity (p : PolynomialCode) : ℕ :=
  (p.terms.map fun t => t.2.length).foldr max 0

/-- The presentation arity is the right fold of the maximum exponent-vector length over
the term list, starting at zero. -/
theorem arity_eq_foldr (p : PolynomialCode) :
    p.arity = p.terms.foldr (fun t acc => max t.2.length acc) 0 := by
  simp only [arity]
  induction p.terms with
  | nil => rfl
  | cons s ss ih => simp [ih]

/-- The presentation arity of a polynomial code is primitive recursive. -/
theorem primrec_arity : Primrec arity := by
  have hstep : Primrec₂ fun (_ : PolynomialCode) (q : (ℤ × MonomialCode) × ℕ) =>
      max q.1.2.length q.2 :=
    Primrec.nat_max.comp
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr (f := fun p : PolynomialCode => p.terms)
    (g := fun _ : PolynomialCode => (0 : ℕ))
    (h := fun _ q => max q.1.2.length q.2) primrec_terms (Primrec.const 0) hstep
  exact h.of_eq fun p => (arity_eq_foldr p).symm

/-- Evaluating the empty exponent vector always returns the multiplicative unit. -/
@[simp] theorem evalMonomial_nil (x : List ℕ) : evalMonomial [] x = 1 := rfl

/-- The empty polynomial code evaluates to zero at every assignment. -/
@[simp] theorem eval_mk_nil (x : List ℕ) : eval ⟨[]⟩ x = 0 := rfl

/-! ### Zero-extension

Padding an assignment with zeros never changes a value, with no hypothesis at all: the
variables being supplied were already being read as zero.
-/

/-- Appending only zero values to an assignment does not change monomial evaluation. -/
theorem evalMonomial_append_zeros (e : MonomialCode) (x z : List ℕ) (hz : ∀ v ∈ z, v = 0) :
    evalMonomial e (x ++ z) = evalMonomial e x := by
  induction e generalizing x z with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil =>
      cases z with
      | nil => rfl
      | cons c cs =>
        obtain rfl : c = 0 := hz c (by simp)
        have hrec : evalMonomial es cs = evalMonomial es [] := by
          simpa using ih [] cs fun v hv => hz v (by simp [hv])
        simp [evalMonomial, hrec]
    | cons v vs =>
      simp only [List.cons_append, evalMonomial]
      rw [ih vs z hz]

/-- Appending only zero values to an assignment does not change polynomial evaluation. -/
theorem eval_append_zeros (p : PolynomialCode) (x z : List ℕ) (hz : ∀ v ∈ z, v = 0) :
    p.eval (x ++ z) = p.eval x := by
  simp only [eval]
  congr 1
  exact List.map_congr_left fun t _ => by rw [evalMonomial_append_zeros t.2 x z hz]

/-- Zero-extension: padding an assignment with zeros is invisible. -/
theorem eval_append_replicate_zero (p : PolynomialCode) (x : List ℕ) (k : ℕ) :
    p.eval (x ++ List.replicate k 0) = p.eval x :=
  p.eval_append_zeros x _ fun _ hv => List.eq_of_mem_replicate hv

/-! ### Append-invariance under the arity bound

Once an assignment is at least as long as the arity, appending anything is invisible: the
extra values are never read.
-/

/-- Once an assignment covers an exponent vector, appended values do not affect monomial evaluation. -/
theorem evalMonomial_append_of_length_le {e : MonomialCode} {x : List ℕ} (h : e.length ≤ x.length)
    (y : List ℕ) : evalMonomial e (x ++ y) = evalMonomial e x := by
  induction e generalizing x with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil => simp at h
    | cons v vs =>
      simp only [List.cons_append, evalMonomial]
      rw [ih (by simpa using h)]

/-- Every exponent-vector length is bounded by the fold maximum of the list lengths. -/
theorem length_le_foldr_max {l : List (ℤ × MonomialCode)} {t : ℤ × MonomialCode} (ht : t ∈ l) :
    t.2.length ≤ (l.map fun s => s.2.length).foldr max 0 := by
  induction l with
  | nil => cases ht
  | cons s ss ih =>
    rcases List.mem_cons.mp ht with rfl | hts
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hts) (Nat.le_max_right _ _)

/-- Every term exponent vector has length at most the code arity. -/
theorem length_le_arity {p : PolynomialCode} {t : ℤ × MonomialCode} (ht : t ∈ p.terms) :
    t.2.length ≤ p.arity :=
  length_le_foldr_max ht

/-- An assignment covering the code arity is unaffected by appending further values. -/
theorem eval_append_of_arity_le {p : PolynomialCode} {x : List ℕ} (h : p.arity ≤ x.length)
    (y : List ℕ) : p.eval (x ++ y) = p.eval x := by
  simp only [eval]
  congr 1
  exact List.map_congr_left fun t ht => by
    rw [evalMonomial_append_of_length_le (Nat.le_trans (length_le_arity ht) h)]

/-- Padding a natural assignment with zeros and truncating it to any length `m` at least the
polynomial code's arity preserves its value. -/
theorem exists_length_eq_eval_eq (p : PolynomialCode) (x : List ℕ) {m : ℕ}
    (hm : p.arity ≤ m) : ∃ y : List ℕ, y.length = m ∧ p.eval y = p.eval x := by
  let padded := x ++ List.replicate m 0
  have hlen : (padded.take m).length = m := by
    simp only [padded, List.length_take, List.length_append, List.length_replicate]
    omega
  refine ⟨padded.take m, hlen, ?_⟩
  have hcover : p.arity ≤ (padded.take m).length := by
    rw [hlen]
    exact hm
  calc
    p.eval (padded.take m) = p.eval (padded.take m ++ padded.drop m) :=
      (eval_append_of_arity_le hcover _).symm
    _ = p.eval padded := congrArg p.eval (List.take_append_drop m padded)
    _ = p.eval x := eval_append_replicate_zero p x m



/-- The value of a monomial at an integer assignment, by structural recursion on the exponent
vector and the assignment in parallel. Variables past the end of the assignment are taken to be
`0`, exactly as in `evalMonomial`. -/
def evalMonomialInt : MonomialCode → List ℤ → ℤ
  | [], _ => 1
  | e :: es, [] => (0 : ℤ) ^ e * evalMonomialInt es []
  | e :: es, v :: vs => v ^ e * evalMonomialInt es vs

/-- The value of an encoded polynomial at an integer assignment. -/
def evalInt (p : PolynomialCode) (x : List ℤ) : ℤ :=
  (p.terms.map fun t => t.1 * evalMonomialInt t.2 x).sum

/-- Evaluating the empty exponent vector at an integer assignment returns one. -/
@[simp] theorem evalMonomialInt_nil (x : List ℤ) : evalMonomialInt [] x = 1 := rfl

/-- The empty polynomial code evaluates to zero at every integer assignment. -/
@[simp] theorem evalInt_mk_nil (x : List ℤ) : evalInt ⟨[]⟩ x = 0 := rfl

/-- Evaluation of a nonempty polynomial code splits into its first term and the remaining code. -/
@[simp] theorem evalInt_mk_cons (t : ℤ × MonomialCode) (ts : List (ℤ × MonomialCode))
    (x : List ℤ) :
    evalInt ⟨t :: ts⟩ x = t.1 * evalMonomialInt t.2 x + evalInt ⟨ts⟩ x := by
  simp [evalInt]

/-! ### Agreement with the natural evaluation -/

/-- Integer monomial evaluation agrees with natural evaluation after casting assignments. -/
theorem evalMonomialInt_map_natCast :
    ∀ (m : MonomialCode) (x : List ℕ),
      evalMonomialInt m (x.map (Nat.cast : ℕ → ℤ)) = evalMonomial m x
  | [], _ => rfl
  | _ :: es, [] => by
    have ih : evalMonomialInt es [] = evalMonomial es [] := by
      simpa using evalMonomialInt_map_natCast es []
    simp only [List.map_nil, evalMonomialInt, evalMonomial, ih]
  | _ :: es, v :: vs => by
    simp only [List.map_cons, evalMonomialInt, evalMonomial,
      evalMonomialInt_map_natCast es vs]

/-- **The two evaluations agree on natural assignments.** This is what makes the natural and
integer formulations comparable: a natural root is an integer root of the same code. -/
theorem evalInt_map_natCast (p : PolynomialCode) (x : List ℕ) :
    evalInt p (x.map (Nat.cast : ℕ → ℤ)) = eval p x := by
  simp only [evalInt, eval, evalMonomialInt_map_natCast]


/-! ### Normalising an integer assignment

The two solvability predicates quantify over arbitrary-length lists, while a block layout needs a
fixed length. These are the integer analogues of the natural-root padding lemmas, added because
the difference substitution consumes them — nothing more general. -/

/-- Appending zero entries to an integer assignment does not change monomial evaluation. -/
theorem evalMonomialInt_append_zeros (e : MonomialCode) (x z : List ℤ) (hz : ∀ v ∈ z, v = 0) :
    evalMonomialInt e (x ++ z) = evalMonomialInt e x := by
  induction e generalizing x z with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil =>
      cases z with
      | nil => rfl
      | cons c cs =>
        obtain rfl : c = 0 := hz c (by simp)
        have hrec : evalMonomialInt es cs = evalMonomialInt es [] := by
          simpa using ih [] cs fun v hv => hz v (by simp [hv])
        simp [evalMonomialInt, hrec]
    | cons v vs =>
      simp only [List.cons_append, evalMonomialInt]
      rw [ih vs z hz]

/-- Appending zero entries to an integer assignment does not change polynomial evaluation. -/
theorem evalInt_append_zeros (p : PolynomialCode) (x z : List ℤ) (hz : ∀ v ∈ z, v = 0) :
    p.evalInt (x ++ z) = p.evalInt x := by
  simp only [evalInt]
  congr 1
  exact List.map_congr_left fun t _ => by rw [evalMonomialInt_append_zeros t.2 x z hz]

/-- Padding an integer assignment with replicated zeros does not change polynomial evaluation. -/
theorem evalInt_append_replicate_zero (p : PolynomialCode) (x : List ℤ) (k : ℕ) :
    p.evalInt (x ++ List.replicate k 0) = p.evalInt x :=
  p.evalInt_append_zeros x _ fun _ hv => List.eq_of_mem_replicate hv

/-- Once an assignment covers a monomial, appending entries does not change its evaluation. -/
theorem evalMonomialInt_append_of_length_le {e : MonomialCode} {x : List ℤ}
    (h : e.length ≤ x.length) (y : List ℤ) :
    evalMonomialInt e (x ++ y) = evalMonomialInt e x := by
  induction e generalizing x with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil => simp at h
    | cons v vs =>
      simp only [List.cons_append, evalMonomialInt]
      rw [ih (by simpa using h)]

/-- Once an assignment covers a polynomial code arity, appending entries does not change evaluation. -/
theorem evalInt_append_of_arity_le {p : PolynomialCode} {x : List ℤ} (h : p.arity ≤ x.length)
    (y : List ℤ) : p.evalInt (x ++ y) = p.evalInt x := by
  simp only [evalInt]
  congr 1
  exact List.map_congr_left fun t ht => by
    rw [evalMonomialInt_append_of_length_le (Nat.le_trans (length_le_arity ht) h)]

/-- **Every integer assignment normalises to any length at least the arity.** Pad with zeros,
then truncate; both steps are invisible to the value. -/
theorem exists_length_eq_evalInt_eq (p : PolynomialCode) (x : List ℤ) {m : ℕ}
    (hm : p.arity ≤ m) : ∃ y : List ℤ, y.length = m ∧ p.evalInt y = p.evalInt x := by
  refine ⟨(x ++ List.replicate m 0).take m, ?_, ?_⟩
  · simp only [List.length_take, List.length_append, List.length_replicate]
    omega
  · have hsplit : (x ++ List.replicate m 0)
        = (x ++ List.replicate m 0).take m ++ (x ++ List.replicate m 0).drop m := by
      simp
    have hlen : p.arity ≤ ((x ++ List.replicate m 0).take m).length := by
      simp only [List.length_take, List.length_append, List.length_replicate]
      omega
    calc p.evalInt ((x ++ List.replicate m 0).take m)
        = p.evalInt ((x ++ List.replicate m 0).take m ++ (x ++ List.replicate m 0).drop m) :=
          (evalInt_append_of_arity_le hlen _).symm
      _ = p.evalInt (x ++ List.replicate m 0) := by rw [← hsplit]
      _ = p.evalInt x := evalInt_append_replicate_zero p x _

/-- For every integer assignment there is an assignment of length exactly the polynomial code's
arity with the same evaluation. -/
theorem exists_length_eq_arity_evalInt_eq (p : PolynomialCode) (x : List ℤ) :
    ∃ y : List ℤ, y.length = p.arity ∧ p.evalInt y = p.evalInt x :=
  exists_length_eq_evalInt_eq p x (Nat.le_refl _)

variable {n m : ℕ}

/-- The variable-index contract orders input variables before witness variables. -/
def varIndex (n m : ℕ) : Fin n ⊕ Fin m → ℕ :=
  Sum.elim (fun i : Fin n => i.val) (fun j : Fin m => n + j.val)

/-- The variable-index map agrees with the standard finite sum equivalence. -/
theorem varIndex_eq (n m : ℕ) : varIndex n m = fun v => ((finSumFinEquiv v : Fin (n + m)) : ℕ) := by
  funext v
  cases v <;> simp [varIndex]

/-- Every variable index lies below the combined input and witness arity. -/
theorem varIndex_lt (v : Fin n ⊕ Fin m) : varIndex n m v < n + m := by
  rw [varIndex_eq]
  exact (finSumFinEquiv v).isLt

/-- The variable-index map is injective. -/
theorem varIndex_injective : Function.Injective (varIndex n m) := by
  rw [varIndex_eq]
  exact Fin.val_injective.comp finSumFinEquiv.injective

/-- Increment the exponent at coordinate `k` in every term of a polynomial code. -/
def mulX (k : ℕ) (q : PolynomialCode) : PolynomialCode :=
  ⟨q.terms.map fun t => (t.1, t.2.set k (t.2.getD k 0 + 1))⟩

/-- Multiplication by a variable preserves exponent-vector lengths. -/
theorem length_mem_mulX {k : ℕ} {q : PolynomialCode} {N : ℕ}
    (hq : ∀ t ∈ q.terms, t.2.length = N) :
    ∀ t ∈ (mulX k q).terms, t.2.length = N := by
  simp only [mulX]
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  simpa using hq s hs


/-- A list of known length is `List.ofFn` of the corresponding function. -/
theorem ofFn_getD_of_length_eq {l : List ℕ} {m : ℕ} (hl : l.length = m) :
    List.ofFn (fun i : Fin m => l.getD i 0) = l := by
  subst hl
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- Assembling a `List.ofFn` from a `Fin`-indexed tuple is primitive recursive. -/
theorem primrec_ofFn {n : ℕ} : Primrec fun x : Fin n → ℕ => List.ofFn x :=
  Primrec.list_ofFn fun i => Primrec.fin_app.comp Primrec.id (Primrec.const i)


end PolynomialCode

/-- Hilbert's tenth problem over the naturals asks whether an encoded polynomial has a
natural-number assignment at which its value is zero. The witness list can have any length. -/
def NatSolvable (p : PolynomialCode) : Prop := ∃ x : List ℕ, p.eval x = 0

/-- A polynomial code is naturally solvable exactly when some list of natural numbers
evaluates to zero under the code. -/
theorem natSolvable_iff (p : PolynomialCode) :
    NatSolvable p ↔ ∃ x : List ℕ, p.eval x = 0 := Iff.rfl

/-- Natural solvability is equivalent to having a root of length exactly the code's arity.
Padding with zeros and truncating to the arity works for roots of any initial length. -/
theorem natSolvable_iff_arity (p : PolynomialCode) :
    NatSolvable p ↔ ∃ x : List ℕ, x.length = p.arity ∧ p.eval x = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hlen, hy⟩ := p.exists_length_eq_eval_eq x (Nat.le_refl p.arity)
    exact ⟨y, hlen, hy.trans hx⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩

/-- Hilbert's tenth problem over the integers asks whether an encoded polynomial has
an integer root. The witness list can have any length. -/
def IntSolvable (p : PolynomialCode) : Prop := ∃ x : List ℤ, p.evalInt x = 0

/-- An encoded polynomial is solvable over the integers exactly when it evaluates to
zero on some list of integers. -/
theorem intSolvable_iff (p : PolynomialCode) :
    IntSolvable p ↔ ∃ x : List ℤ, p.evalInt x = 0 := Iff.rfl

namespace PolynomialCode

/-- Roots may be taken in `List.ofFn` form at any length at least the arity. Thus unrestricted natural roots
can equivalently be expressed using `Fin`-indexed witnesses. -/
theorem hasNatRoot_iff_fin_of_arity_le {p : PolynomialCode} {m : ℕ} (h : p.arity ≤ m) :
    NatSolvable p ↔ ∃ y : Fin m → ℕ, p.eval (List.ofFn y) = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hlen, hy⟩ := p.exists_length_eq_eval_eq x h
    refine ⟨fun i => y.getD i 0, ?_⟩
    rw [ofFn_getD_of_length_eq hlen]
    exact hy.trans hx
  · rintro ⟨y, hy⟩
    exact ⟨List.ofFn y, hy⟩

end PolynomialCode

end Hilbert10
