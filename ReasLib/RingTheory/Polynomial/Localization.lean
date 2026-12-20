/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Evaluation ideals of polynomial rings

Given an ideal `m` of a commutative ring `A` and a point `a : A`,
`Polynomial.evaluationIdeal m a` consists of the polynomials whose
value at `a` lies in `m`. Evaluation is surjective because constant
polynomials realize every value in `A`, so the evaluation ideal
is maximal whenever `m` is maximal.
-/

@[expose] public section

noncomputable section

universe u

namespace Polynomial

variable {A : Type u} [CommRing A]

/-- The ideal of polynomials whose value at `a` belongs to `m`. -/
def evaluationIdeal (m : Ideal A) (a : A) : Ideal A[X] :=
  Ideal.comap (evalRingHom a) m

/-- The evaluation ideal of a maximal ideal is maximal. -/
instance evaluationIdeal.isMaximal (m : Ideal A) (a : A) [m.IsMaximal] :
    (evaluationIdeal m a).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (evalRingHom a) (eval_surjective a)

end Polynomial
