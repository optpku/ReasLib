/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.LinearMap.Projector
public import Mathlib.LinearAlgebra.Isomorphisms
public import ReasLib.LinearAlgebra.QuotientByIdeal
public import ReasLib.LinearAlgebra.QuotientByIdeal.Scalar
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Projector ranges modulo an ideal

This leaf owns the first-isomorphism comparison for an idempotent range after quotienting by an
ideal multiple.  The ambient quotient map is kept abstract: free-module presentations such as
`Finsupp` and `Fin n → R` belong to their own leaves and only supply the three hypotheses below.
-/

@[expose] public section

universe u v w

namespace LinearMap.QuotientByIdeal

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-! The public map and quotient equivalence are separated so consumers can use the induced map,
its kernel, or the final equivalence independently. -/

end LinearMap.QuotientByIdeal
