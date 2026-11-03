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

namespace MvPolynomial.FermatQuadric

/-- The Fermat equation `X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2` in `k[x, y, z]`, with
`X 0`, `X 1`, `X 2` corresponding to `x`, `y`, `z`. -/
def equation (k : Type u) [Field k] : MvPolynomial (Fin 3) k :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

/-- The principal relation ideal `(x ^ 2 + y ^ 2 + z ^ 2)` in `k[x, y, z]`. -/
def relationIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {equation k}

/-- The affine Fermat quadric `k[x, y, z] ⧸ (x ^ 2 + y ^ 2 + z ^ 2)`. -/
abbrev Ring (k : Type u) [Field k] :=
  MvPolynomial (Fin 3) k ⧸ relationIdeal k

/-- The irrelevant ideal `(x, y, z)` in the affine Fermat quadric. -/
def irrelevantIdeal (k : Type u) [Field k] : Ideal (Ring k) :=
  Ideal.map (Ideal.Quotient.mk (relationIdeal k)) (Ideal.span {X 0, X 1, X 2})

end MvPolynomial.FermatQuadric
