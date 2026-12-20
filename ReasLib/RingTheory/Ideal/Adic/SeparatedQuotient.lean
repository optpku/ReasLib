/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Separated Quotients for Adic Filtrations

This leaf owns the quotient by the intersection of the powers of an ideal.
The module quotient is definitionally mathlib's `Hausdorffification`, so it
retains its existing universal-property API while gaining the canonical action
of the corresponding separated quotient ring.
-/

@[expose] public section

universe u v

namespace Ideal

variable {R : Type u} [CommRing R]

/-- The ideal `⋂ n, I ^ n` of elements infinitesimal for the `I`-adic
filtration. -/
@[stacks 065N "adic separated quotient"]
abbrev adicIntersection (I : Ideal R) : Ideal R :=
  ⨅ n : ℕ, I ^ n

/-- The submodule `⋂ n, I ^ n M` of elements infinitesimal for the `I`-adic
filtration on `M`. -/
@[stacks 065N "adic separated quotient module"]
abbrev adicIntersectionSubmodule (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] : Submodule R M :=
  ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)

/-- The quotient ring obtained by killing the `I`-adic intersection ideal. -/
@[stacks 065N "adic separated quotient"]
abbrev adicSeparatedQuotient (I : Ideal R) : Type u :=
  R ⧸ adicIntersection I

/-- The quotient of an `R`-module by its `I`-adic intersection submodule.
This is definitionally `Hausdorffification I M`. -/
@[stacks 065N "adic separated quotient module"]
abbrev adicSeparatedQuotientModule (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] : Type v :=
  M ⧸ adicIntersectionSubmodule I M

namespace adicSeparatedQuotientModule

variable {M : Type v} [AddCommGroup M] [Module R M]

end adicSeparatedQuotientModule

end Ideal
