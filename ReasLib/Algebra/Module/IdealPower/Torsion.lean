/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Submodules annihilated by powers of an ideal

The definitions here are independent of schemes and of a chosen presentation
of the ideal.  They provide the torsion submodules and quotient maps used by
ideal-power comparison constructions.
-/

@[expose] public section

noncomputable section

universe u v

namespace Ideal

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

/-- The submodule of elements annihilated by `I ^ n`. -/
abbrev powerAnnihilatedSubmodule (I : Ideal R) (M : Type v) [AddCommMonoid M] [Module R M]
    (n : ℕ) : Submodule R M :=
  Submodule.torsionBySet R M ((I ^ n : Ideal R) : Set R)

section QuotientMaps

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end QuotientMaps

end Ideal
