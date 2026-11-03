/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.AtPrime.Basic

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
