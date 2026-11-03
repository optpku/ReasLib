/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Operations

/-!
# First-order expansion of polynomial evaluation
-/

@[expose] public section

noncomputable section

universe uA uC uι

namespace MvPolynomial

variable {A : Type uA} {C : Type uC} {ι : Type uι}
  [CommRing A] [CommRing C] [Algebra A C]

end MvPolynomial
