/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The standard grading of a multivariable polynomial ring

The total-degree grading of a multivariable polynomial ring has degree-zero piece canonically
equivalent to the coefficient ring.
-/

@[expose] public section

noncomputable section

universe u v

namespace MvPolynomial

/-- The standard total-degree grading of a multivariable polynomial ring. -/
def standardGrading (σ : Type u) (R : Type v) [CommRing R] :
    ℕ → Submodule R (MvPolynomial σ R) :=
  homogeneousSubmodule σ R

namespace standardGrading

/-- The standard total-degree grading carries the canonical graded-algebra structure. -/
instance instGradedAlgebra (σ : Type u) (R : Type v) [CommRing R] :
    GradedAlgebra (standardGrading σ R) := by
  change GradedAlgebra (homogeneousSubmodule σ R)
  exact MvPolynomial.gradedAlgebra

/-- The canonical constant-polynomial embedding into the degree-zero graded piece. -/
noncomputable def degreeZeroC (σ : Type u) (R : Type v) [CommRing R] (r : R) :
    standardGrading σ R 0 :=
  ⟨MvPolynomial.C r, by
    change IsHomogeneous (MvPolynomial.C r : MvPolynomial σ R) 0
    exact @MvPolynomial.isHomogeneous_C σ R _ r⟩

end standardGrading
end MvPolynomial
