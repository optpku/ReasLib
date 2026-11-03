/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.QuotSMulTop.FiniteLength

@[expose] public section

/-!
# Noetherian intermediate algebras in dimension one

Intermediate subalgebras of finite-dimensional fraction-field extensions of
one-dimensional Noetherian domains are Noetherian.  The dimension bound is
available both as a typeclass and as an equality of Krull dimensions.
-/

universe u v

namespace Subalgebra

variable {R : Type u} {L : Type v}

/- Proof strategy: use the finite-dimensional fraction-field lattice and the
finite-length principal-quotient owner to show every nonzero ideal of `A` is
finitely generated, then apply the ideal criterion for Noetherian rings. -/

/- Proof strategy: derive `Ring.KrullDimLE 1 R` from `hdim` and invoke the
canonical `Subalgebra.isNoetherianRing_of_dimLEOne` instance. -/

/-!
The next declarations give the ideal and finite-length ingredients of the
Krull--Akizuki argument separately.
-/

end Subalgebra
