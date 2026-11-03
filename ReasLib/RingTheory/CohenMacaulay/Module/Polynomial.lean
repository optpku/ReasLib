/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Module.Local

/-!
# Polynomial base change of locally Cohen--Macaulay modules

This leaf owns the finite-variable polynomial base-change theorem for a locally
Cohen--Macaulay module.  The variable type is an arbitrary finite type rather
than a presentation-specific `Fin n`; the latter is a chapter-facing
specialization.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.LocallyCohenMacaulay

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {σ : Type w} [Finite σ]

end Module.LocallyCohenMacaulay
