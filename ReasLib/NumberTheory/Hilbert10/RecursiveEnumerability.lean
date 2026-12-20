/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.Hilbert10.PolynomialCodeComputability
public import ReasLib.NumberTheory.Hilbert10.NormalForm
import ReasLib.NumberTheory.Hilbert10.PolynomialCodeRepresents

/-!
# Recursive enumerability of Diophantine predicates

A Diophantine predicate on finite tuples of natural numbers has a polynomial normal
form with finitely many witness variables. Encoding that polynomial makes the zero
test computable for each input and candidate witness tuple. Searching over witness
tuples proves that the predicate is recursively enumerable.
-/

public section

namespace Hilbert10

open PolynomialCode

/-- A Diophantine predicate on finite tuples of natural numbers is recursively enumerable.
A finite polynomial normal form provides the computable zero test for the witness search. -/
theorem Dioph.rePred {n : ℕ} {R : (Fin n → ℕ) → Prop} (h : Dioph {x : Fin n → ℕ | R x}) :
    REPred R := by
  obtain ⟨m, p, hp⟩ := (dioph_iff_exists_fin_mvPolynomial R).mp h
  obtain ⟨q, _, hq⟩ := exists_code_representsNat hp
  refine (ComputablePred.rePred_exists (computablePred_eval_zero_ofFn q n m)).of_eq fun x => ?_
  exact (hq x).symm

end Hilbert10
