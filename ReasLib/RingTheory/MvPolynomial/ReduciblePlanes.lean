/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

noncomputable section

universe u

namespace MvPolynomial.ReduciblePlanes

/-- The relation ideal `(x z, x w, y z, y w)` in `k[x, y, z, w]`, with
`X 0`, `X 1`, `X 2`, `X 3` corresponding to `x`, `y`, `z`, `w`. -/
def relationIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span {X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3}

/-- The coordinate ring of the union of the planes `V(x, y)` and `V(z, w)`. -/
abbrev Ring (k : Type u) [Field k] :=
  MvPolynomial (Fin 4) k ⧸ relationIdeal k

/-- The irrelevant ideal `(x, y, z, w)` in the union of two coordinate planes. -/
def irrelevantIdeal (k : Type u) [Field k] : Ideal (Ring k) :=
  Ideal.map (Ideal.Quotient.mk (relationIdeal k))
    (Ideal.span {X 0, X 1, X 2, X 3})

end MvPolynomial.ReduciblePlanes
