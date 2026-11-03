/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Multiplicity

universe u v

#check (CategoryTheory.CochainComplex.multiplicity :
  ∀ {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) (ZMod 2)),
    IsFiniteLength R (K.homology 0) → IsFiniteLength R (K.homology 1) → ℤ)

