/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Computability.Primrec.Int
public import ReasLib.Computability.REPred
import ReasLib.Computability.PrimrecNat
public import ReasLib.NumberTheory.Hilbert10.PolynomialCode
public import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Computability of polynomial-code evaluation

Each integer coefficient is the difference of two natural parts. Evaluation is thus
the integer difference of two natural-valued sums, with each monomial value computed
as a product of natural powers using zero for missing assignment entries.
-/

@[expose] public section

namespace Hilbert10

namespace PolynomialCode

/-- Evaluate a monomial in `ℕ` as a product of natural powers. The empty exponent vector
gives one. Assignment entries beyond the end of the list are taken to be zero. -/
def natEvalMonomial : MonomialCode → List ℕ → ℕ
  | [], _ => 1
  | e :: es, [] => 0 ^ e * natEvalMonomial es []
  | e :: es, v :: vs => v ^ e * natEvalMonomial es vs

/-- Integer-valued monomial evaluation at a natural assignment is the cast to `ℤ` of the
natural-valued evaluation at the same assignment. -/
theorem evalMonomial_eq_cast (e : MonomialCode) (x : List ℕ) :
    evalMonomial e x = (natEvalMonomial e x : ℤ) := by
  induction e generalizing x with
  | nil => rfl
  | cons a es ih =>
    cases x with
    | nil => simp only [evalMonomial, natEvalMonomial, ih]; push_cast; ring
    | cons v vs => simp only [evalMonomial, natEvalMonomial, ih]; push_cast; ring

/-- Sum the monomial values at the given assignment, weighted by the nonnegative parts
of their coefficients. -/
def evalPos (p : PolynomialCode) (x : List ℕ) : ℕ :=
  (p.terms.map fun t => t.1.toNat * natEvalMonomial t.2 x).sum

/-- Sum the monomial values at the given assignment, weighted by the magnitudes of the
negative parts of their coefficients. -/
def evalNeg (p : PolynomialCode) (x : List ℕ) : ℕ :=
  (p.terms.map fun t => Int.natNegPart t.1 * natEvalMonomial t.2 x).sum

/-- The integer sum over a list of signed monomials is the difference of the corresponding
natural contribution sums, each cast to `ℤ`. -/
theorem sum_evalMonomial_eq_sub (x : List ℕ) (ts : List (ℤ × MonomialCode)) :
    (ts.map fun t => t.1 * evalMonomial t.2 x).sum =
      ((ts.map fun t => t.1.toNat * natEvalMonomial t.2 x).sum : ℤ) -
        ((ts.map fun t => Int.natNegPart t.1 * natEvalMonomial t.2 x).sum : ℤ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, evalMonomial_eq_cast, Int.mul_natCast_eq_sub_natParts]
    push_cast
    ring

/-- The value of a polynomial code is the difference of its positive and negative
contribution sums, each cast to `ℤ`. -/
theorem eval_eq_sub (p : PolynomialCode) (x : List ℕ) :
    p.eval x = (evalPos p x : ℤ) - (evalNeg p x : ℤ) :=
  sum_evalMonomial_eq_sub x p.terms

/-! #### Computability of the natural-valued pieces -/

/-- Natural-valued monomial evaluation is primitive recursive jointly in the exponent
vector and the assignment. -/
theorem primrec₂_natEvalMonomial : Primrec₂ natEvalMonomial := by
  -- Parallel recursion on the exponent vector and the assignment, as a left fold that
  -- carries the unconsumed assignment in the accumulator.
  have key : ∀ (e : MonomialCode) (x : List ℕ) (a : ℕ),
      (e.foldl (fun q ei => (q.1 * q.2.headI ^ ei, q.2.tail)) (a, x)).1 =
        a * natEvalMonomial e x := by
    intro e
    induction e with
    | nil => intro x a; simp [natEvalMonomial]
    | cons ei es ih =>
      intro x a
      cases x with
      | nil =>
        have hdef : (default : ℕ) = 0 := rfl
        simp only [List.foldl_cons, ih, natEvalMonomial, List.headI_nil, List.tail_nil, hdef]
        ring
      | cons v vs =>
        simp only [List.foldl_cons, ih, natEvalMonomial, List.headI_cons, List.tail_cons]
        ring
  have hstep : Primrec₂ fun (_ : MonomialCode × List ℕ) (q : (ℕ × List ℕ) × ℕ) =>
      (q.1.1 * q.1.2.headI ^ q.2, q.1.2.tail) :=
    Primrec.pair
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_pow.comp
          (Primrec.list_headI.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_tail.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have h := Primrec.list_foldl (f := fun a : MonomialCode × List ℕ => a.1)
    (g := fun a : MonomialCode × List ℕ => ((1 : ℕ), a.2))
    (h := fun _ q => (q.1.1 * q.1.2.headI ^ q.2, q.1.2.tail))
    Primrec.fst (Primrec.pair (Primrec.const 1) Primrec.snd) hstep
  exact (Primrec.fst.comp h).of_eq fun a => by rw [key a.1 a.2 1, one_mul]

/-- The positive contribution sum is primitive recursive jointly in the polynomial code
and the assignment. -/
theorem primrec₂_evalPos : Primrec₂ evalPos := by
  have hstep : Primrec₂ fun (a : PolynomialCode × List ℕ) (q : (ℤ × MonomialCode) × ℕ) =>
      q.1.1.toNat * natEvalMonomial q.1.2 a.2 + q.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.int_toNat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (primrec₂_natEvalMonomial.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr (f := fun a : PolynomialCode × List ℕ => a.1.terms)
    (g := fun _ : PolynomialCode × List ℕ => (0 : ℕ))
    (h := fun a q => q.1.1.toNat * natEvalMonomial q.1.2 a.2 + q.2)
    (primrec_terms.comp Primrec.fst) (Primrec.const 0) hstep
  refine h.of_eq fun a => ?_
  simp only [evalPos]
  induction a.1.terms with
  | nil => rfl
  | cons t ts ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

/-- The negative contribution sum is primitive recursive jointly in the polynomial code
and the assignment. -/
theorem primrec₂_evalNeg : Primrec₂ evalNeg := by
  have hstep : Primrec₂ fun (a : PolynomialCode × List ℕ) (q : (ℤ × MonomialCode) × ℕ) =>
      Int.natNegPart q.1.1 * natEvalMonomial q.1.2 a.2 + q.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.int_natNegPart.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (primrec₂_natEvalMonomial.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr (f := fun a : PolynomialCode × List ℕ => a.1.terms)
    (g := fun _ : PolynomialCode × List ℕ => (0 : ℕ))
    (h := fun a q => Int.natNegPart q.1.1 * natEvalMonomial q.1.2 a.2 + q.2)
    (primrec_terms.comp Primrec.fst) (Primrec.const 0) hstep
  refine h.of_eq fun a => ?_
  simp only [evalNeg]
  induction a.1.terms with
  | nil => rfl
  | cons t ts ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

/-- Evaluation of an encoded polynomial is primitive recursive in the code and the
assignment jointly. -/
theorem primrec₂_eval : Primrec₂ eval := by
  have h := Primrec.int_subNat.comp primrec₂_evalPos primrec₂_evalNeg
  exact h.of_eq fun a => (eval_eq_sub a.1 a.2).symm

/-- Evaluation of an encoded polynomial is computable in the code and the assignment
jointly. -/
theorem computable₂_eval : Computable₂ eval := primrec₂_eval.to_comp

/-- For a fixed polynomial code, testing whether its value is zero at the concatenation
of two finite tuples of natural numbers is computable. -/
theorem computablePred_eval_zero_ofFn (q : PolynomialCode) (n m : ℕ) :
    ComputablePred fun z : (Fin n → ℕ) × (Fin m → ℕ) =>
      q.eval (List.ofFn z.1 ++ List.ofFn z.2) = 0 := by
  have hlist : Primrec fun z : (Fin n → ℕ) × (Fin m → ℕ) => List.ofFn z.1 ++ List.ofFn z.2 :=
    Primrec.list_append.comp (primrec_ofFn.comp Primrec.fst) (primrec_ofFn.comp Primrec.snd)
  exact PrimrecPred.computablePred
    (PrimrecRel.comp Primrec.eq (primrec₂_eval.comp (Primrec.const q) hlist) (Primrec.const 0))

/-- Testing whether an encoded polynomial evaluates to zero at a list of natural numbers
is computable jointly in the code and the assignment. -/
theorem computablePred_eval_zero : ComputablePred fun z : PolynomialCode × List ℕ =>
    z.1.eval z.2 = 0 :=
  PrimrecPred.computablePred
    (PrimrecRel.comp Primrec.eq (primrec₂_eval.comp Primrec.fst Primrec.snd) (Primrec.const 0))

end PolynomialCode

/-- Hilbert's tenth problem over the naturals is recursively enumerable: one can search
for a finite list of natural numbers at which the given polynomial code evaluates to zero. -/
theorem rePred_natSolvable : REPred NatSolvable :=
  (ComputablePred.rePred_exists PolynomialCode.computablePred_eval_zero).of_eq
    fun p => (natSolvable_iff p).symm

end Hilbert10
