/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GradedAlgebra.Quotient
public import ReasLib.RingTheory.MvPolynomial.Homogenization
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

noncomputable section

universe u

namespace MvPolynomial.Homogenization.HomogenizedIdeal.Positive

variable {R : Type u} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.decomposition
attribute [local instance] MvPolynomial.HomogeneousSubmodule.gradedMonoid

/-- The standard positive-degree shift of the homogenized ideal of an affine ideal. -/
@[stacks 052N "positive shifted homogenized ideal"]
noncomputable abbrev ideal {n : ℕ} (I : Ideal (MvPolynomial (Fin n) R)) :
    Ideal (MvPolynomial (Fin (n + 1)) R) :=
  HomogenizedIdeal.atLeast (R := R) I 1

/-- The quotient grading carried by the positive shifted homogenized ideal. -/
@[stacks 052N "positive shifted homogenized quotient grading"]
noncomputable abbrev grading {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) (d : ℕ) :
    Submodule R (MvPolynomial (Fin (n + 1)) R ⧸ ideal (R := R) I) :=
  GradedAlgebra.Quotient.grading
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    (ideal (R := R) I) d

end MvPolynomial.Homogenization.HomogenizedIdeal.Positive

end
