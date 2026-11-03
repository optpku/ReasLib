/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Calculus
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.BaseChange
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace DPPolynomial.DeRham

section AlgebraicComparison

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J) (ι : Type u)
variable {M : Type u} [AddCommGroup M] [Module B M]

end AlgebraicComparison

end DPPolynomial.DeRham

end
