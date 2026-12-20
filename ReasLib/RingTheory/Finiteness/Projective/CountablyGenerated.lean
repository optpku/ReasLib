/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import ReasLib.Algebra.Module.CountablyGenerated.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Countably generated projective modules

This leaf owns the conjunction of countable generation and projectivity, parallel to
`Module.FiniteProjective`, together with its elementary projections and scalar extension.

@stack 058Y
@stack 0590
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module

/-- An `R`-module is countably generated projective when it is both countably generated and
projective. -/
@[stacks 058Y "countably generated projective modules"]
def CountablyGeneratedProjective (R : Type u) (M : Type v) [Semiring R]
    [AddCommMonoid M] [Module R M] : Prop :=
  Module.CountablyGenerated R M ∧ Module.Projective R M

namespace CountablyGeneratedProjective

section Basic

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Basic

section BaseChange

variable {R : Type u} {S : Type w} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end BaseChange

end CountablyGeneratedProjective

namespace Projective

variable {R : Type u} [Ring R]

end Projective

end Module
