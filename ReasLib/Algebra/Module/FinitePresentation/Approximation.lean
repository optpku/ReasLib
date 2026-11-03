/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.LinearAlgebra.QuotientByIdeal

/-!
# Finite-presentation approximations modulo an ideal

This file records an approximation of a finite module by a finitely presented
module that is unchanged after reduction modulo a fixed ideal.
-/

@[expose] public section

universe u v

namespace Module.FinitePresentation

variable {B : Type u} [CommRing B]
variable {N : Type v} [AddCommGroup N] [Module B N]

end Module.FinitePresentation
