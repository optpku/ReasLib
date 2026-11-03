/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero.Multiplicity
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u v

variable {R : Type u} [Ring R]

/- 42.2.2.1: The Herbrand multiplicity of the two-periodic complex `(M, 0, ψ)` is
`length R (cokernel ψ) - length R (kernel ψ)`. -/

