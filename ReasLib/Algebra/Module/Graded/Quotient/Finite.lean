/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ReasLib.Algebra.Module.Graded.Quotient.RestrictScalars
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite homogeneous pieces of restricted-scalar quotients

This leaf isolates the linear-algebraic part of the usual graded-submodule argument.  A grading is
recorded over a base ring `R`, while the submodule defining the quotient may be owned by a larger
ring `S`.  The quotient component is the range of the restricted quotient map, and the source
component splits into its intersection with the submodule and that range.

The statements are intentionally indexed one component at a time.  Consumers that know finiteness
for a whole family can pass the corresponding component instance, without rebuilding local
instances or importing a polynomial/Hilbert-function layer.
-/

@[expose] public section

noncomputable section

universe u v w x

namespace DirectSum.Decomposition

variable {ι : Type u} [DecidableEq ι]
variable {R : Type v} [Ring R]
variable {S : Type w} [Ring S] [SMul R S]
variable {M : Type x} [AddCommGroup M] [Module R M] [Module S M]
variable [IsScalarTower R S M]

namespace quotientGradingRestrictScalars

end quotientGradingRestrictScalars

end DirectSum.Decomposition

namespace DirectSum.Decomposition

section Finrank

variable {ι : Type u} [DecidableEq ι]
variable {R : Type v} [DivisionRing R]
variable {S : Type w} [Ring S] [SMul R S]
variable {M : Type x} [AddCommGroup M] [Module R M] [Module S M]
variable [IsScalarTower R S M]

namespace quotientGradingRestrictScalars

end quotientGradingRestrictScalars

end Finrank

end DirectSum.Decomposition
