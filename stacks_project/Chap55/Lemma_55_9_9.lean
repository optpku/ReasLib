/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.DivisorSequence

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 55.9.9: In Situation 55.9.3, the reduced special fibre admits a finite chain
of effective Cartier divisors ending at the primitive special-fibre divisor. Each step adds
one reduced irreducible component, and the global-sections algebra of every stage is a field
finite-dimensional over the residue field. -/

