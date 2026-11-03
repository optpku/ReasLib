/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.CommutatorQuotient.FiniteProjective

/-!
# Finite-projective traces into the commutator quotient

The shared finite-projective trace extends the standard finite free trace,
with values in `R♮`.
-/

universe u v w

open Ring
open scoped Ring

#check (LinearMap.FiniteProjective.traceNatural :
    ∀ {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M],
    Module.End R M →+ R♮)

