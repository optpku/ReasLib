/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic

/-!
# Two-Periodic Endomorphism Complexes with Zero First Differential

This file defines a two-periodic endomorphism complex with first differential zero and records
the computation of its underlying object and differentials.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {X : C}

/-- The two-periodic endomorphism complex with first differential zero and second
differential `ψ`. -/
def ofZero (ψ : X ⟶ X) : TwoPeriodicEndomorphism C where
  X := X
  d₀ := 0
  d₁ := ψ
  d₀_d₁ := zero_comp
  d₁_d₀ := comp_zero

end CategoryTheory.TwoPeriodicEndomorphism
