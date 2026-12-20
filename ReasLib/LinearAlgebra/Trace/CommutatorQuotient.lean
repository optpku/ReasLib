/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ReasLib.Algebra.Ring.CommutatorQuotient

/-!
# Trace of a free left module into the commutator quotient

The additive traces `Matrix.traceNatural` and `LinearMap.traceNatural`
take values in `R♮`. Endomorphisms of the standard free left module
are represented by right matrix action `a(v) = v ᵥ* A`.
-/

@[expose] public section

universe u v

open Ring

namespace Matrix

variable (n : Type v) (R : Type u) [Fintype n] [NonUnitalNonAssocRing R]

/-- The trace of a square matrix, as an additive map into the commutator quotient. -/
def traceNatural : Matrix n n R →+ CommutatorQuotient R :=
  CommutatorQuotient.mk.comp (traceAddMonoidHom n R)

end Matrix

namespace LinearMap

variable {R : Type u} [Ring R] {n : Type v} [Fintype n] [DecidableEq n]

/-- The trace of a left-linear endomorphism of the standard free module `n → R`,
as the class of the diagonal sum of its right-acting matrix. -/
def traceNatural : Module.End R (n → R) →+ CommutatorQuotient R :=
  (Matrix.traceNatural n R).comp toMatrixRight'.toLinearMap.toAddMonoidHom

end LinearMap
