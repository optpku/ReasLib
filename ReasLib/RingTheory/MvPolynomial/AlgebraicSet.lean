/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Algebraic sets in affine space

Algebraic sets are zero loci of polynomial ideals. In finitely many variables,
they can be defined by finitely many polynomial equations.
-/

@[expose]
public section

universe u v

namespace MvPolynomial

variable {σ : Type v} {k : Type u} [Field k]

/-- A subset of affine space is algebraic if it is the zero locus of an ideal of
polynomials. -/
def IsAlgebraicSet (Z : Set (σ → k)) : Prop :=
  ∃ I : Ideal (MvPolynomial σ k), Z = zeroLocus k I

namespace IsAlgebraicSet

end IsAlgebraicSet

end MvPolynomial
