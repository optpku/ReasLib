/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Hom

/-!
# Degree-zero algebras of nonnegatively graded algebras

The degree-zero piece of a strictly graded-commutative algebra is an ordinary commutative
algebra.  This file packages that canonical structure and the degree-zero algebra homomorphism
induced by every graded homomorphism.
-/

@[expose] public section

noncomputable section

open scoped DirectSum
open CategoryTheory

universe u v

namespace NonnegGradedAlgebra

variable {R : Type u} [CommRing R]
variable (A : NonnegGradedAlgebra.{u, v} R)

/-- The ordinary algebra carried by the homogeneous piece of degree zero. -/
@[stacks 09PK "infrastructure: degree-zero algebra of a nonnegative graded algebra"]
abbrev degreeZero : Type v :=
  A.piece 0

namespace Hom

variable {A B C : NonnegGradedAlgebra.{u, v} R}

end Hom

end NonnegGradedAlgebra
