/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import ReasLib.Algebra.Module.Graded.NatToInt
public import ReasLib.Algebra.Module.Graded.Hilbert
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Rank
public import ReasLib.LinearAlgebra.Dimension.FractionRing

/-!
# Weighted polynomial grading and Hilbert function of type (2, 3)

The polynomial ring in two variables with weights `2` and `3` has a locally finite
integer grading. Its Hilbert function counts weighted monomials and does not eventually
agree with a polynomial.
-/

@[expose] public section

noncomputable section

universe u

open MvPolynomial CategoryTheory.ModuleCat GradedModule

namespace MvPolynomial.Weights23

/-- The weight function assigning degree `2` to `x` and degree `3` to `y`. -/
def weight (i : Fin 2) : ℕ :=
  if i = 0 then 2 else 3

variable (k : Type u) [Field k]

/-- The polynomial ring `k[x, y]`, with variables indexed by `Fin 2`. -/
abbrev PolynomialRing :=
  MvPolynomial (Fin 2) k

/-- The weighted homogeneous grading on `k[x, y]` of type `(2, 3)`. -/
abbrev grading : ℕ → Submodule k (PolynomialRing k) :=
  weightedHomogeneousSubmodule k weight

/-- The canonical graded-algebra structure on the type-`(2, 3)` weighted polynomial grading. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grading k) :=
  weightedGradedAlgebra k weight

/-- The integer-indexed grading of `k[x, y]` obtained by extending the natural grading by `⊥`. -/
abbrev integerGrading : ℤ → Submodule k (PolynomialRing k) :=
  DirectSum.Decomposition.natToIntGrading (grading k)

end MvPolynomial.Weights23
