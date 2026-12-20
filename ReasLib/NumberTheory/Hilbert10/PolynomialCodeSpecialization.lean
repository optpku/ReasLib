/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeComputability
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring

/-!
# Specializing the initial variables of a polynomial code

Specialization evaluates the initial segment of each term at the supplied parameter values.
It folds the resulting powers into the coefficient and drops the consumed exponents.
The ordered term list retains its length, including duplicate terms and terms with zero
coefficients.
-/

@[expose] public section

namespace Hilbert10

namespace PolynomialCode

/-- Specialize one term: fold the parameter powers into the coefficient, and drop the
exponents that have been consumed. -/
def specializeTerm (params : List ℕ) (t : ℤ × MonomialCode) : ℤ × MonomialCode :=
  (eval ⟨[(t.1, t.2.take params.length)]⟩ params, t.2.drop params.length)

/-- Substitute `params` for the initial variables, shifting the remaining ones down. -/
def instantiate (p : PolynomialCode) (params : List ℕ) : PolynomialCode :=
  ⟨p.terms.map (specializeTerm params)⟩

/-- Evaluating a singleton code multiplies the coefficient `c` by the value of the
monomial with exponent vector `e` at `x`. -/
@[simp] theorem eval_singleton (c : ℤ) (e : MonomialCode) (x : List ℕ) :
    eval ⟨[(c, e)]⟩ x = c * evalMonomial e x := by
  simp [eval]

/-! ### Evaluation -/

/-- Splitting an assignment splits a monomial's value: the exponents consumed by `params`
contribute a factor computed from `params` alone. Holds for every `e` and `params`, with no
length hypothesis. If `e` is shorter than `params`, the second factor is `1`. -/
theorem evalMonomial_append_split (e : MonomialCode) (params w : List ℕ) :
    evalMonomial e (params ++ w) =
      evalMonomial (e.take params.length) params * evalMonomial (e.drop params.length) w := by
  induction params generalizing e with
  | nil => simp
  | cons a rest ih =>
    cases e with
    | nil => simp [evalMonomial]
    | cons ei es =>
      simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
        evalMonomial, ih es]
      ring

/-- Evaluating after specialization at `params` agrees with evaluating at
`params ++ witnesses`. Assigning zero to missing variables makes the identity hold for
arbitrary lengths of both lists. -/
theorem eval_instantiate (p : PolynomialCode) (params witnesses : List ℕ) :
    (p.instantiate params).eval witnesses = p.eval (params ++ witnesses) := by
  simp only [instantiate, eval, List.map_map]
  induction p.terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih, specializeTerm,
      eval_singleton, evalMonomial_append_split t.2 params witnesses]
    ring

/-! ### Arity -/

/-- If all exponent vectors in `ts` have length at most `N`, the maximum of their
lengths after dropping `k` entries, with initial value zero, is at most `N - k`. -/
theorem foldr_max_drop_le (k : ℕ) :
    ∀ (ts : List (ℤ × MonomialCode)) (N : ℕ), (∀ t ∈ ts, t.2.length ≤ N) →
      (ts.map fun t => ((t.2.drop k).length)).foldr max 0 ≤ N - k := by
  intro ts
  induction ts with
  | nil => intro _ _; simp
  | cons t ts ih =>
    intro N hts
    simp only [List.map_cons, List.foldr_cons]
    refine max_le ?_ (ih N fun s hs => hts s (List.mem_cons_of_mem _ hs))
    have := hts t (List.mem_cons_self ..)
    simp only [List.length_drop]
    omega

/-- The presentation arity after specializing `p` at `params` is at most the original
arity minus the length of `params`, with subtraction truncated at zero. -/
theorem arity_instantiate (p : PolynomialCode) (params : List ℕ) :
    (p.instantiate params).arity ≤ p.arity - params.length := by
  have h := foldr_max_drop_le params.length p.terms p.arity fun t ht => length_le_arity ht
  calc (p.instantiate params).arity
      = (p.terms.map fun t => (t.2.drop params.length).length).foldr max 0 := by
        simp [instantiate, arity, Function.comp_def, specializeTerm]
    _ ≤ p.arity - params.length := h

/-! ### Computability -/

/-- Term specialization is primitive recursive jointly in the parameter list and the
term, given as a signed coefficient and an exponent vector. -/
theorem primrec₂_specializeTerm :
    Primrec₂ fun (params : List ℕ) (t : ℤ × MonomialCode) => specializeTerm params t := by
  have hparams : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.1 := Primrec.fst
  have hlen : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.1.length :=
    Primrec.list_length.comp hparams
  have hcoeff : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hexp : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.2.2 :=
    Primrec.snd.comp Primrec.snd
  have htake : Primrec fun a : List ℕ × (ℤ × MonomialCode) => a.2.2.take a.1.length :=
    Primrec.list_take.comp hlen hexp
  have hcode : Primrec fun a : List ℕ × (ℤ × MonomialCode) =>
      (⟨[(a.2.1, a.2.2.take a.1.length)]⟩ : PolynomialCode) :=
    primrec_mk.comp (Primrec.list_cons.comp (Primrec.pair hcoeff htake) (Primrec.const []))
  exact Primrec.pair (primrec₂_eval.comp hcode hparams)
    (Primrec.list_drop.comp hlen hexp)

/-- Specializing a polynomial code at initial variable values is primitive recursive
jointly in the code and the parameter list. -/
theorem primrec₂_instantiate : Primrec₂ instantiate := by
  have hg : Primrec₂ fun (a : PolynomialCode × List ℕ) (t : ℤ × MonomialCode) =>
      specializeTerm a.2 t :=
    primrec₂_specializeTerm.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have h := Primrec.list_map (primrec_terms.comp Primrec.fst) hg
  exact (primrec_mk.comp h).of_eq fun _ => rfl

/-- Specializing a polynomial code at initial variable values is computable jointly in
the code and the parameter list. -/
theorem computable₂_instantiate : Computable₂ instantiate := primrec₂_instantiate.to_comp

end PolynomialCode

end Hilbert10
