/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import ReasLib.RingTheory.Coherent.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import ReasLib.RingTheory.Ideal.BaseChange
import ReasLib.RingTheory.MvPolynomial.FiniteVariables
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherence of multivariate polynomial rings

Coherence of a multivariate polynomial ring can be checked on its finite-variable polynomial
subrings. In particular, polynomial rings in arbitrarily many variables over a Noetherian ring
are coherent.
-/

@[expose] public section

universe u v

namespace MvPolynomial

end MvPolynomial
